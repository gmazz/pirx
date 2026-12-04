/-
Interpreter: the built-in functions of `core.kernel` (docs/core-kernel.md).

The elaborator declares them as axioms (`Pirx/Core/kernel.px`, bodies
`prim.builtin`); here they get their meaning, on run-time values:

* a `Term` or `Level` is a constructor value (`Value.ctor`, tags in the order
  of the declarations in `kernel.px`), converted to and from the kernel's
  `Expr` and `Level` with explicit stacks, so a term of any depth converts
  without native recursion; the kernel's own limits then refuse what is too
  deep (`termTooDeep`), and levels deeper than its level limit are refused
  before they reach it;
* a `kernel.Env` is `Value.kenv`: the kernel environment, the names in the
  order they were added, and the work limit set by `kernel.limit`;
* results are the values of `Result`, `Option`, `List`, `bool`, `nat`, `str`
  and `()`; every refusal of the kernel is an `Err` with the kernel's message.

Terms under a context (`infer`, `whnf`, `normalize`, `is_def_eq`): the types
of the context become local variables of one kernel run, the outermost (the
last of the list) first, each checked to be a type; the terms are
instantiated with them, and a result is abstracted over them again, so it is
expressed in the same context.

Everything here is outside the trusted kernel and uses only its public
functions (`Pirx/Kernel/*.lean` is not changed). `load` runs the commands of
the text format like `Pirx.Kernel.Text.runCommand`, with the environment's
work limit.
-/
import Pirx.Kernel
import Pirx.Run.Code

namespace Pirx.Run

open Pirx.Kernel

/-! ### Values of `core` types -/

def vOk (v : Value) : Value := .ctor 0 #[v]
def vErr (msg : String) : Value := .ctor 1 #[.str msg]
def vSome (v : Value) : Value := .ctor 0 #[v]
def vNone : Value := .ctor 1 #[]
def vUnit : Value := .ctor 0 #[]
def vBool (b : Bool) : Value := .ctor (if b then 1 else 0) #[]

/-- A `List` value (`Nil` is constructor 0, `Cons` constructor 1). -/
def vList (xs : Array Value) : Value := xs.foldr (fun x acc => .ctor 1 #[x, acc]) (.ctor 0 #[])

/-- Why a built-in cannot give a value: a malformed value (an interpreter
bug, status 2), or something the kernel refuses (an `Err` value). -/
inductive KErr where
  | internal (msg : String)
  | refuse (msg : String)

abbrev KM := Except KErr

def bad {α : Type} (msg : String) : KM α := throw (.internal msg)

/-- The elements of a `List` value, without recursion. -/
def listItems (v : Value) : KM (Array Value) := do
  let mut out : Array Value := #[]
  let mut cur := v
  repeat
    match cur with
    | .ctor 0 _ => return out
    | .ctor 1 #[h, t] =>
      out := out.push h
      cur := t
    | _ => bad "malformed list"
  return out

def kStr (v : Value) : KM String :=
  match v with
  | .str s => pure s
  | v => bad s!"expected a string, got {v.kindName}"

def kNat (v : Value) : KM Nat :=
  match v with
  | .nat n => pure n
  | v => bad s!"expected a number, got {v.kindName}"

def kEnv (v : Value) : KM KEnv :=
  match v with
  | .kenv e => pure e
  | v => bad s!"expected a kernel environment, got {v.kindName}"

def limitsOf (ke : KEnv) : Limits :=
  match ke.steps with
  | some n => { maxSteps := n }
  | none => {}

/-- A kernel refusal as an `Err` message. -/
def kernelMsg (e : KernelException) : String := Text.errorMessage e

/-! ### Values to kernel terms -/

inductive LTask where
  | visit (v : Value)
  | succ | max | imax

/-- A `Level` value as a kernel level (no check of its depth). -/
def levelOfValue (v : Value) : KM Level := do
  let mut tasks : Array LTask := #[.visit v]
  let mut out : Array Level := #[]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .visit v =>
      match v with
      | .ctor 0 #[] => out := out.push .zero
      | .ctor 1 #[a] => tasks := (tasks.push .succ).push (.visit a)
      | .ctor 2 #[a, b] => tasks := ((tasks.push .max).push (.visit b)).push (.visit a)
      | .ctor 3 #[a, b] => tasks := ((tasks.push .imax).push (.visit b)).push (.visit a)
      | .ctor 4 #[.str s] => out := out.push (.param s)
      | _ => bad "malformed level"
    | .succ =>
      let some a := out.back? | bad "malformed level"
      out := out.pop.push (.succ a)
    | .max | .imax =>
      let some b := out.back? | bad "malformed level"
      out := out.pop
      let some a := out.back? | bad "malformed level"
      out := out.pop.push (if t matches .max then .max a b else .imax a b)
  match out with
  | #[l] => return l
  | _ => bad "malformed level"

inductive TTask where
  | visit (v : Value)
  /-- Build a node of this tag from the last results. -/
  | build (tag : Nat)

/-- A `Term` value as a kernel term, binders named `x`. With `forKernel`,
levels deeper than the kernel's level limit are refused (the kernel would
walk them recursively before checking their depth). -/
def exprOfValue (v : Value) (forKernel : Bool := true) : KM Expr := do
  let maxLevel := ({} : Limits).maxLevelDepth
  let level (lv : Value) : KM Level := do
    let l ← levelOfValue lv
    if forKernel && l.depth > maxLevel then throw (.refuse (kernelMsg { err := .termTooDeep }))
    return l
  let mut tasks : Array TTask := #[.visit v]
  let mut out : Array Expr := #[]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .visit v =>
      match v with
      | .ctor 0 #[.nat i] => out := out.push (.bvar i)
      | .ctor 1 #[l] => out := out.push (.sort (← level l))
      | .ctor 2 #[.str n, ls] =>
        let mut lvls : Array Level := #[]
        for l in ← listItems ls do lvls := lvls.push (← level l)
        out := out.push (.const n lvls.toList)
      | .ctor 3 #[f, a] => tasks := ((tasks.push (.build 3)).push (.visit a)).push (.visit f)
      | .ctor 4 #[d, b] => tasks := ((tasks.push (.build 4)).push (.visit b)).push (.visit d)
      | .ctor 5 #[d, b] => tasks := ((tasks.push (.build 5)).push (.visit b)).push (.visit d)
      | .ctor 6 #[d, x, b] =>
        tasks := (((tasks.push (.build 6)).push (.visit b)).push (.visit x)).push (.visit d)
      | .ctor 7 #[.nat n] => out := out.push (.natLit n)
      | .ctor 8 #[.str s] => out := out.push (.strLit s)
      | _ => bad "malformed term"
    | .build tag =>
      let k := if tag == 6 then 3 else 2
      if out.size < k then bad "malformed term"
      let xs := out.extract (out.size - k) out.size
      for _ in [0:k] do out := out.pop
      match tag, xs with
      | 3, #[f, a] => out := out.push (.app f a)
      | 4, #[d, b] => out := out.push (.lam "x" d b)
      | 5, #[d, b] => out := out.push (.pi "x" d b)
      | 6, #[d, x, b] => out := out.push (.letE "x" d x b)
      | _, _ => bad "malformed term"
  match out with
  | #[e] => return e
  | _ => bad "malformed term"

/-! ### Kernel terms to values -/

inductive VTask (α : Type) where
  | visit (x : α)
  /-- A constructor of this tag whose fields are the last `n` results. -/
  | build (tag : Nat) (n : Nat)

/-- Pop the last `n` results as the fields of constructor `tag`. -/
def buildNode (out : Array Value) (tag n : Nat) : Array Value := Id.run do
  let fs := out.extract (out.size - n) out.size
  let mut out := out
  for _ in [0:n] do out := out.pop
  return out.push (.ctor tag fs)

/-- A kernel level as a `Level` value. -/
def valueOfLevel (l : Level) : Value := Id.run do
  let mut tasks : Array (VTask Level) := #[.visit l]
  let mut out : Array Value := #[]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .visit l =>
      match l with
      | .zero => out := out.push (.ctor 0 #[])
      | .succ a => tasks := (tasks.push (.build 1 1)).push (.visit a)
      | .max a b => tasks := ((tasks.push (.build 2 2)).push (.visit b)).push (.visit a)
      | .imax a b => tasks := ((tasks.push (.build 3 2)).push (.visit b)).push (.visit a)
      | .param p => out := out.push (.ctor 4 #[.str p])
    | .build tag n => out := buildNode out tag n
  return out.back?.getD (.ctor 0 #[])

/-- A closed or open kernel term (no free variables) as a `Term` value. -/
def valueOfExpr (e : Expr) : KM Value := do
  let mut tasks : Array (VTask Expr) := #[.visit e]
  let mut out : Array Value := #[]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .visit e =>
      match e with
      | .bvar i => out := out.push (.ctor 0 #[.nat i])
      | .fvar _ => bad "a free variable in a kernel result"
      | .sort l => out := out.push (.ctor 1 #[valueOfLevel l])
      | .const n ls => out := out.push (.ctor 2 #[.str n, vList (ls.toArray.map valueOfLevel)])
      | .app f a => tasks := ((tasks.push (.build 3 2)).push (.visit a)).push (.visit f)
      | .lam _ d b => tasks := ((tasks.push (.build 4 2)).push (.visit b)).push (.visit d)
      | .pi _ d b => tasks := ((tasks.push (.build 5 2)).push (.visit b)).push (.visit d)
      | .letE _ d x b =>
        tasks := (((tasks.push (.build 6 3)).push (.visit b)).push (.visit x)).push (.visit d)
      | .natLit n => out := out.push (.ctor 7 #[.nat n])
      | .strLit s => out := out.push (.ctor 8 #[.str s])
    | .build tag n => out := buildNode out tag n
  match out with
  | #[v] => return v
  | _ => bad "internal error converting a term"

/-! ### Printing (`show`) -/

/-- A level as `nf` prints it; a level too deep for the kernel (which `nf`
never prints) is printed without simplification and without recursion. -/
def showLevel (l : Level) : String := Id.run do
  if l.depth ≤ ({} : Limits).maxLevelDepth then return Text.printLevel l
  if !l.hasParam then
    -- the number it denotes, as `nf` prints a level without parameters
    let mut tasks : Array (Sum Level Nat) := #[.inl l]
    let mut vals : Array Nat := #[]
    repeat
      let some t := tasks.back? | break
      tasks := tasks.pop
      match t with
      | .inl l =>
        match l with
        | .zero | .param _ => vals := vals.push 0
        | .succ a => tasks := (tasks.push (.inr 0)).push (.inl a)
        | .max a b => tasks := ((tasks.push (.inr 1)).push (.inl b)).push (.inl a)
        | .imax a b => tasks := ((tasks.push (.inr 2)).push (.inl b)).push (.inl a)
      | .inr 0 => vals := vals.pop.push (vals.back?.getD 0 + 1)
      | .inr k =>
        let y := vals.back?.getD 0
        vals := vals.pop
        let x := vals.back?.getD 0
        vals := vals.pop.push (if k == 2 && y == 0 then 0 else Nat.max x y)
    return toString (vals.back?.getD 0)
  let mut out := ""
  let mut tasks : Array (Sum Level String) := #[.inl l]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .inr s => out := out ++ s
    | .inl l =>
      match l with
      | .zero => out := out ++ "0"
      | .param p => out := out ++ p
      | .succ a => tasks := ((tasks.push (.inr ")")).push (.inl a)).push (.inr "(succ ")
      | .max a b =>
        tasks := ((((tasks.push (.inr ")")).push (.inl b)).push (.inr " ")).push (.inl a)).push (.inr "(max ")
      | .imax a b =>
        tasks := ((((tasks.push (.inr ")")).push (.inl b)).push (.inr " ")).push (.inl a)).push (.inr "(imax ")
  return out

inductive PTask' where
  | expr (e : Expr) (d : Nat)
  | text (s : String)

/-- The text of a term exactly as `Pirx.Kernel.Text.printExpr` writes it (the
printer of `nf`), with an explicit stack: the binder at depth `d` is `xd`, a
variable with no binder in the term is `#N`. -/
def showExpr (e : Expr) : String := Id.run do
  let mut out := ""
  let mut tasks : Array PTask' := #[.expr e 0]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .text s => out := out ++ s
    | .expr e d =>
      match e with
      | .bvar i => out := out ++ (if i < d then s!"x{d - 1 - i}" else s!"#{i - d}")
      | .fvar id => out := out ++ s!"_local{id}"
      | .const n [] => out := out ++ n
      | .const n ls => out := out ++ "(@ " ++ n ++ " " ++ " ".intercalate (ls.map showLevel) ++ ")"
      | .app .. =>
        let args := e.getAppArgs
        tasks := tasks.push (.text ")")
        for k in [0:args.size] do
          tasks := (tasks.push (.expr args[args.size - 1 - k]! d)).push (.text " ")
        tasks := (tasks.push (.expr e.getAppFn d)).push (.text "(")
      | .lam _ ty b =>
        tasks := ((((tasks.push (.text ")")).push (.expr b (d + 1))).push (.text ") ")).push (.expr ty d)).push
          (.text s!"(fn (x{d} ")
      | .pi _ ty b =>
        tasks := ((((tasks.push (.text ")")).push (.expr b (d + 1))).push (.text ") ")).push (.expr ty d)).push
          (.text s!"(pi (x{d} ")
      | .letE _ ty v b =>
        tasks := ((((((tasks.push (.text ")")).push (.expr b (d + 1))).push (.text ") ")).push (.expr v d)).push
          (.text " ")).push (.expr ty d)).push (.text s!"(let (x{d} ")
      | .sort l => out := out ++ "(sort " ++ showLevel l ++ ")"
      | .natLit n => out := out ++ Text.natToDecimal n
      | .strLit s => out := out ++ "\"" ++ Text.escape s ++ "\""
  return out

/-! ### `same` and `hash` -/

/-- Two values node by node, without recursion. -/
def valueSame (a b : Value) : Bool := Id.run do
  let mut stack : Array (Value × Value) := #[(a, b)]
  repeat
    let some (x, y) := stack.back? | break
    stack := stack.pop
    match x, y with
    | .ctor t fs, .ctor u gs =>
      if t != u || fs.size != gs.size then return false
      for i in [0:fs.size] do stack := stack.push (fs[i]!, gs[i]!)
    | .nat m, .nat n => if m != n then return false
    | .str s, .str t => if s != t then return false
    | .erased, .erased => pure ()
    | _, _ => return false
  return true

/-- A hash of a value built from constructors, numbers and strings. -/
def valueHash (v : Value) : UInt64 := Id.run do
  let mut tasks : Array (VTask Value) := #[.visit v]
  let mut out : Array UInt64 := #[]
  repeat
    let some t := tasks.back? | break
    tasks := tasks.pop
    match t with
    | .visit v =>
      match v with
      | .ctor tag fs =>
        tasks := tasks.push (.build tag fs.size)
        for k in [0:fs.size] do tasks := tasks.push (.visit fs[fs.size - 1 - k]!)
      | .nat n => out := out.push (mixHash 11 (hash n))
      | .str s => out := out.push (mixHash 13 (hash s))
      | _ => out := out.push 7
    | .build tag n =>
      let hs := out.extract (out.size - n) out.size
      for _ in [0:n] do out := out.pop
      out := out.push (hs.foldl mixHash (mixHash 17 (hash tag)))
  return out.back?.getD 0

/-! ### Kernel calls -/

/-- The result of a kernel call as a value: `Ok` of the converted result, or
`Err` with the kernel's message. -/
def ofKernel {α : Type} (r : Except KernelException α) (f : α → KM Value) : KM Value :=
  match r with
  | .ok a => do return vOk (← f a)
  | .error e => return vErr (kernelMsg e)

/-- Run `k` on terms under the context `ctx` (`Var 0` has the type at the
head of `ctx`; the type at position `i` uses the variables after it): the
context types become local variables, outermost first, each checked to be a
type, and the terms are instantiated with them. -/
def runInCtx {α : Type} (ke : KEnv) (ctx : Array Expr) (ts : Array Expr)
    (k : Methods → Array Expr → Array Expr → TC α) : Except KernelException α :=
  TC.run ke.env [] (limits := limitsOf ke) fun m => do
    let n := ctx.size
    let mut fvars : Array Expr := #[]
    for j in [0:n] do
      let i := n - 1 - j
      let ty ← TC.guardTerm ctx[i]!
      let ty ← TC.instantiateRev ty fvars
      if ty.hasLooseBVars then throw .looseBVar
      let _ ← ensureSort m (← m.inferType ty false) ty
      fvars := fvars.push (← TC.mkLocal s!"#{i}" ty)
    let mut out : Array Expr := #[]
    for t in ts do
      let t ← TC.guardTerm t
      let t ← TC.instantiateRev t fvars
      if t.hasLooseBVars then throw .looseBVar
      out := out.push t
    k m fvars out

/-- A result of `runInCtx` expressed in the context again. -/
def closeOver (fvars : Array Expr) (r : Expr) : TC Expr := do
  let r ← TC.abstractFVars r (fvars.map TC.fvarId!)
  if r.hasFVar then throw (.other "internal error: a local variable escapes the context")
  return r

/-- The context list and the terms of a call under a context. -/
def ctxTerms (ctxV : Value) (ts : Array Value) : KM (Array Expr × Array Expr) := do
  let mut ctx : Array Expr := #[]
  for c in ← listItems ctxV do ctx := ctx.push (← exprOfValue c)
  let mut es : Array Expr := #[]
  for t in ts do es := es.push (← exprOfValue t)
  return (ctx, es)

/-- A name of the text format: what `add_def` and `add_axiom` accept. -/
def validName (n : String) : Bool := Text.isName n && !Text.reserved.contains n

/-! ### `load`: the commands of the text format, with the work limit -/

/-- One command, as `Pirx.Kernel.Text.runCommand` runs it, with `limits`;
also the names it adds, in order. -/
def runCommandL (limits : Limits) (env : Environment) : Text.SExp → Text.R (Environment × Array String)
  | .list p (.atom q cmd :: args) => do
    let kr {α : Type} (x : Except KernelException α) : Text.R α := Text.kernelR p x
    let term (lps : List Name) (s : Text.SExp) : Text.R Expr :=
      Text.elabTerm { env, lps } (Text.maxNesting + 1) [] s
    let level (lps : List Name) (s : Text.SExp) : Text.R Level := Text.elabLevel lps (Text.maxNesting + 1) s
    let decl (mk : ConstantVal → Option Expr → Declaration) (hasValue : Bool) :
        Text.R (Environment × Array String) := do
      let (nm, ls, ty, val?) ← match args, hasValue with
        | [n, ls, t], false => pure (n, ls, t, none)
        | [n, ls, t, v], true => pure (n, ls, t, some v)
        | _, _ =>
          throw (p, s!"malformed `{cmd}`: expected ({cmd} NAME (LEVELS) TYPE{if hasValue then " VALUE" else ""})")
      let name ← Text.nameOf "name" nm
      if env.contains name then throw (nm.pos, s!"`{name}` is already declared")
      let lps ← Text.levelParamsOf ls
      let type ← term lps ty
      let value? ← val?.mapM (term lps)
      let env ← kr (addDecl env (mk { name, levelParams := lps, type } value?) limits)
      return (env, #[name])
    let check (n : Nat) : Text.R (List Name × List Text.SExp) := do
      match args with
      | ls :: rest =>
        if rest.length != n then throw (p, s!"malformed `{cmd}`: expected {n} arguments after the level parameters")
        return (← Text.levelParamsOf ls, rest)
      | [] => throw (p, s!"malformed `{cmd}`: expected the level parameters")
    let levelCheck (f : Level → Level → Option Bool) (want : Bool) (what : String) :
        Text.R (Environment × Array String) := do
      let (lps, xs) ← check 2
      let (a, b) := (xs[0]!, xs[1]!)
      let (la, lb) := (← level lps a, ← level lps b)
      match f la lb with
      | none => throw (p, "level comparison needs too many case splits")
      | some r =>
        if r != want then throw (p, s!"{cmd} failed: {Text.printLevel la} {what} {Text.printLevel lb}")
        return (env, #[])
    match cmd with
    | "axiom" => decl (fun cv _ => .axiomDecl { toConstantVal := cv }) false
    | "def" => decl (fun cv v =>
        .defnDecl { toConstantVal := cv, value := v.getD default, hints := .opaque }) true
    | "theorem" => decl (fun cv v => .thmDecl { toConstantVal := cv, value := v.getD default }) true
    | "opaque" => decl (fun cv v => .opaqueDecl { toConstantVal := cv, value := v.getD default }) true
    | "check-type" => do
      let (lps, xs) ← check 2
      let e ← term lps xs[0]!
      let t ← term lps xs[1]!
      if ← kr (checkHasType env lps e t limits) then return (env, #[])
      let actual ← kr (inferClosed env lps e limits)
      throw (p, s!"check-type failed: `{Text.printExpr {} e}` has type `{Text.printExpr {} actual}`, not `{Text.printExpr {} t}`")
    | "check-eq" | "check-neq" => do
      let (lps, xs) ← check 2
      let a ← term lps xs[0]!
      let b ← term lps xs[1]!
      let r ← kr (isDefEqClosed env lps a b limits)
      if r != (cmd == "check-eq") then
        throw (p, s!"{cmd} failed: `{Text.printExpr {} a}` and `{Text.printExpr {} b}` are {if r then "" else "not "}definitionally equal")
      return (env, #[])
    | "check-level-eq" => levelCheck Level.equiv? true "≠"
    | "check-level-neq" => levelCheck Level.equiv? false "="
    | "check-level-le" => levelCheck Level.leq? true "≰"
    | "check-level-nle" => levelCheck Level.leq? false "≤"
    | "nf" => do
      let (lps, xs) ← check 1
      let e ← term lps xs[0]!
      let _ ← kr (normalizeClosed env lps e limits)
      return (env, #[])
    | "type" => do
      let (lps, xs) ← check 1
      let e ← term lps xs[0]!
      let _ ← kr (normalizeTypeClosed env lps e limits)
      return (env, #[])
    | "quot" => do
      if !args.isEmpty then throw (p, "malformed `quot`: expected (quot)")
      let env ← kr (addDecl env .quotDecl limits)
      return (env, #["Quot", "Quot.mk", "Quot.lift", "Quot.ind"])
    | "inductive" => do
      let (nm, ls, ps, ty, ctors) ← match args with
        | nm :: ls :: ps :: ty :: ctors => pure (nm, ls, ps, ty, ctors)
        | _ => throw (p, "malformed `inductive`: expected (inductive NAME (LEVELS) (PARAMS) TYPE (CTOR CTYPE) ...)")
      let name ← Text.nameOf "name" nm
      if env.contains name then throw (nm.pos, s!"`{name}` is already declared")
      let lps ← Text.levelParamsOf ls
      let pItems ← match ps with
        | .list _ items => pure items
        | s => throw (s.pos, "expected a list of parameters ((NAME type) ...)")
      let mut scope : List Name := []
      let mut params : Array (Name × Expr) := #[]
      for it in pItems do
        match it with
        | .list _ [x, t] =>
          let n ← Text.nameOf "parameter name" x
          let t ← Text.elabTerm { env, lps } (Text.maxNesting + 1) scope t
          params := params.push (n, t)
          scope := n :: scope
        | s => throw (s.pos, "malformed parameter: expected (NAME type)")
      let withParams (body : Expr) : Expr :=
        params.foldr (fun (n, t) b => .pi n t b) body
      let type ← Text.elabTerm { env, lps } (Text.maxNesting + 1) scope ty
      let cctx : Text.ElabCtx := { env, lps, extra := [(name, lps.length)] }
      let mut cs : Array (Name × Expr) := #[]
      for c in ctors do
        match c with
        | .list _ [cn, ct] =>
          let n ← Text.nameOf "constructor name" cn
          let t ← Text.elabTerm cctx (Text.maxNesting + 1) scope ct
          cs := cs.push (n, withParams t)
        | s => throw (s.pos, "malformed constructor: expected (NAME type)")
      let d : InductiveDecl :=
        { name, levelParams := lps, numParams := params.size, type := withParams type, ctors := cs.toList }
      let env ← kr (addDecl env (.inductDecl d) limits)
      return (env, #[name] ++ cs.map (·.1) ++ #[name ++ ".rec"])
    | _ => throw (q, s!"unknown command `{cmd}`")
  | s => throw (s.pos, "expected a command: (NAME ...)")

def posMsg (e : Text.Err) : String := s!"{e.1.line}:{e.1.col}: {e.2}"

/-- Every command of a kernel text on top of `ke`; the first error stops it. -/
def loadText (ke : KEnv) (src : String) : Except String KEnv :=
  match Text.parse src with
  | .error e => .error (posMsg e)
  | .ok cmds => Id.run do
    let limits := limitsOf ke
    let mut env := ke.env
    let mut names := ke.names
    for c in cmds do
      match runCommandL limits env c with
      | .ok (e, ns) =>
        env := e
        names := names ++ ns
      | .error e => return .error (posMsg e)
    return .ok { ke with env, names }

/-- One closed term of the text format, names looked up in the environment. -/
def parseTerm (ke : KEnv) (src : String) : Except String Expr :=
  match Text.parse src with
  | .error e => .error (posMsg e)
  | .ok #[s] =>
    match Text.elabTerm { env := ke.env, lps := [] } (Text.maxNesting + 1) [] s with
    | .ok e => .ok e
    | .error e => .error (posMsg e)
  | .ok #[] => .error "1:1: expected a term"
  | .ok cs => .error (posMsg (cs[1]!.pos, s!"expected one term, found {cs.size}"))

/-! ### The functions -/

def kindTag : ConstantInfo → Nat
  | .axiomInfo _ => 0
  | .defnInfo _ => 1
  | .thmInfo _ => 2
  | .opaqueInfo _ => 3
  | .inductInfo _ => 4
  | .ctorInfo _ => 5
  | .recInfo _ => 6
  | .quotInfo _ => 7

/-- Add a declaration with no level parameters. -/
def addOne (ke : KEnv) (name : String) (d : Declaration) : Value :=
  if !validName name then vErr s!"malformed name `{name}`"
  else match addDecl ke.env d (limitsOf ke) with
    | .ok env => vOk (.kenv { ke with env, names := ke.names.push name })
    | .error e => vErr (kernelMsg e)

def applyKernelM (f : KFn) (args : Array Value) : KM Value := do
  if args.size != f.arity then bad s!"a kernel function applied to {args.size} arguments"
  let arg (i : Nat) : Value := args[i]!
  match f with
  | .empty => return .kenv {}
  | .load =>
    let src ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match loadText ke src with
    | .ok ke' => return vOk (.kenv ke')
    | .error m => return vErr m
  | .addDef =>
    let name ← kStr (arg 0)
    let ty ← exprOfValue (arg 1)
    let value ← exprOfValue (arg 2)
    let ke ← kEnv (arg 3)
    return addOne ke name (.defnDecl { name, levelParams := [], type := ty, value, hints := .opaque })
  | .addAxiom =>
    let name ← kStr (arg 0)
    let ty ← exprOfValue (arg 1)
    let ke ← kEnv (arg 2)
    return addOne ke name (.axiomDecl { name, levelParams := [], type := ty })
  | .check =>
    let ty ← exprOfValue (arg 0)
    let value ← exprOfValue (arg 1)
    let ke ← kEnv (arg 2)
    let limits := limitsOf ke
    match checkHasType ke.env [] value ty limits with
    | .ok true => return vOk vUnit
    | .ok false =>
      match inferClosed ke.env [] value limits with
      | .ok actual =>
        return vErr s!"type mismatch: `{Text.printExpr {} value}` has type `{Text.printExpr {} actual}`, not `{Text.printExpr {} ty}`"
      | .error e => return vErr (kernelMsg e)
    | .error e => return vErr (kernelMsg e)
  | .infer | .whnf | .normalize =>
    let (ctx, ts) ← ctxTerms (arg 0) #[arg 1]
    let ke ← kEnv (arg 2)
    let r := runInCtx ke ctx ts fun m fvars ts => do
      let t := ts[0]!
      let ty ← m.inferType t false
      let r ← match f with
        | .infer => pure ty
        | .whnf => m.whnf t
        | _ => normalize m ((limitsOf ke).maxDepth + 1) t
      closeOver fvars r
    ofKernel r valueOfExpr
  | .isDefEq =>
    let (ctx, ts) ← ctxTerms (arg 0) #[arg 1, arg 2]
    let ke ← kEnv (arg 3)
    let r := runInCtx ke ctx ts fun m _ ts => do
      let _ ← m.inferType ts[0]! false
      let _ ← m.inferType ts[1]! false
      m.isDefEq ts[0]! ts[1]!
    ofKernel r (fun b => pure (vBool b))
  | .limit =>
    let n ← kNat (arg 0)
    let ke ← kEnv (arg 1)
    return .kenv { ke with steps := some n }
  | .names => return vList ((← kEnv (arg 0)).names.map Value.str)
  | .kind =>
    let name ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match ke.env.find? name with
    | some c => return vSome (.ctor (kindTag c) #[])
    | none => return vNone
  | .typeOf =>
    let name ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match ke.env.find? name with
    | some c => return vSome (← valueOfExpr c.type)
    | none => return vNone
  | .valueOf =>
    let name ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match ke.env.find? name with
    | some (.defnInfo v) => return vSome (← valueOfExpr v.value)
    | some (.thmInfo v) => return vSome (← valueOfExpr v.value)
    | some (.opaqueInfo v) => return vSome (← valueOfExpr v.value)
    | _ => return vNone
  | .levelParams =>
    let name ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match ke.env.find? name with
    | some c => return vList (c.levelParams.toArray.map Value.str)
    | none => return vList #[]
  | .constructors =>
    let name ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match ke.env.find? name with
    | some (.inductInfo v) => return vList (v.ctors.toArray.map Value.str)
    | _ => return vList #[]
  | .show => return .str (showExpr (← exprOfValue (arg 0) (forKernel := false)))
  | .parse =>
    let src ← kStr (arg 0)
    let ke ← kEnv (arg 1)
    match parseTerm ke src with
    | .ok e => return vOk (← valueOfExpr e)
    | .error m => return vErr m
  | .same => return vBool (valueSame (arg 0) (arg 1))
  | .hash => return .nat (valueHash (arg 0)).toNat

/-- Apply a function of `core.kernel` to all its arguments. A refusal is an
`Err` value; a malformed argument is an interpreter error. -/
def applyKernel (f : KFn) (args : Array Value) : Except String Value :=
  match applyKernelM f args with
  | .ok v => .ok v
  | .error (.refuse msg) => .ok (vErr msg)
  | .error (.internal msg) => .error msg

end Pirx.Run
