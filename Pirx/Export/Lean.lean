/-
`pirx export-lean FILE` (docs/export-lean.md): turn a kernel text file into a
Lean 4 script that hands every declaration and check of the file to Lean's
own kernel. The exporter does not type-check: it reads each command alone,
reports the errors visible in one command, decides which declarations are
bound to Lean's own constants, and writes the commands as data after a fixed
loader (`Pirx/Export/Loader.lean`). Not trusted: Lean's kernel decides.
-/
import Pirx.Kernel.Text
import Pirx.Export.Loader

namespace Pirx.Export

open Pirx.Kernel
open Pirx.Kernel.Text (SExp R nameOf levelParamsOf elabLevel reserved isName maxNesting natToDecimal)

/-! ### Terms

The same reading as `Pirx.Kernel.Text.elabTerm`, without an environment: a
name is the innermost binder of that name, else a constant (whatever its
level arguments). -/

structure TermCtx where
  lps : List Name
  /-- Number literals can be exported (`Nat` is bound to Lean's), or the
  command is not exported. -/
  natOk : Bool
  /-- The command is not exported, so string literals do not matter. -/
  strOk : Bool

def termName (scope : List Name) (p : Pos) (x : String) : R Expr := do
  if reserved.contains x then throw (p, s!"reserved word `{x}` cannot be used as a name")
  if !isName x then throw (p, s!"malformed name `{x}`")
  match scope.idxOf? x with
  | some i => return .bvar i
  | none => return .const x []

def term (c : TermCtx) : Nat → List Name → SExp → R Expr
  | 0, _, s => throw (s.pos, "term nested too deeply")
  | fuel + 1, scope, s =>
    match s with
    | .num p n =>
      if c.natOk then return .natLit n
      else throw (p, "cannot export a number literal: `Nat` is not bound to Lean's `Nat` at this point")
    | .str p v =>
      if c.strOk then return .strLit v
      else throw (p, "cannot export a string literal")
    | .atom _ "Prop" => return .sort .zero
    | .atom _ "Type" => return .sort (.succ .zero)
    | .atom p x => termName scope p x
    | .list p [] => throw (p, "empty application")
    | .list p (.atom _ "@" :: rest) =>
      match rest with
      | .atom q x :: levels => do
        if reserved.contains x then throw (q, s!"reserved word `{x}` cannot be used as a name")
        if !isName x then throw (q, s!"malformed name `{x}`")
        let ls ← levels.mapM (elabLevel c.lps (maxNesting + 1))
        if scope.contains x then
          if ls.isEmpty then termName scope q x
          else throw (q, s!"`{x}` is a bound variable and takes no level arguments")
        else return .const x ls
      | _ => throw (p, "malformed `@`: expected (@ NAME level ...)")
    | .list p (.atom _ "sort" :: rest) =>
      match rest with
      | [l] => return .sort (← elabLevel c.lps (maxNesting + 1) l)
      | _ => throw (p, "malformed `sort`: expected (sort level)")
    | .list p (.atom _ "Type" :: rest) =>
      match rest with
      | [l] => return .sort (.succ (← elabLevel c.lps (maxNesting + 1) l))
      | _ => throw (p, "malformed `Type`: expected Type or (Type level)")
    | .list p (.atom _ "fn" :: rest) =>
      match rest with
      | [.list _ [x, t], b] => do
        let n ← nameOf "binder name" x
        return .lam n (← term c fuel scope t) (← term c fuel (n :: scope) b)
      | _ => throw (p, "malformed `fn`: expected (fn (NAME type) body)")
    | .list p (.atom _ "pi" :: rest) =>
      match rest with
      | [.list _ [x, t], b] => do
        let n ← nameOf "binder name" x
        return .pi n (← term c fuel scope t) (← term c fuel (n :: scope) b)
      | _ => throw (p, "malformed `pi`: expected (pi (NAME type) body)")
    | .list p (.atom _ "->" :: rest) =>
      match rest with
      | [a, b] => do
        -- the anonymous binder cannot be named: "" is not a name
        return .pi "_" (← term c fuel scope a) (← term c fuel ("" :: scope) b)
      | _ => throw (p, "malformed `->`: expected (-> type type)")
    | .list p (.atom _ "let" :: rest) =>
      match rest with
      | [.list _ [x, t, v], b] => do
        let n ← nameOf "binder name" x
        return .letE n (← term c fuel scope t) (← term c fuel scope v) (← term c fuel (n :: scope) b)
      | _ => throw (p, "malformed `let`: expected (let (NAME type value) body)")
    | .list _ (.atom q w :: _) =>
      if w == "succ" || w == "max" || w == "imax" then
        throw (q, s!"reserved word `{w}` cannot be used as a name")
      else app c fuel scope s
    | s => app c fuel scope s
where
  app (c : TermCtx) (fuel : Nat) (scope : List Name) : SExp → R Expr
    | .list p (f :: args) => do
      if args.isEmpty then throw (p, "application without arguments")
      let mut r ← term c fuel scope f
      for a in args do
        r := .app r (← term c fuel scope a)
      return r
    | s => throw (s.pos, "malformed term")

/-! ### Serialization (the postfix format read by the loader) -/

def serLevel : Level → String → String
  | .zero, acc => acc ++ " lz"
  | .succ l, acc => serLevel l acc ++ " ls"
  | .max a b, acc => serLevel b (serLevel a acc) ++ " lm"
  | .imax a b, acc => serLevel b (serLevel a acc) ++ " li"
  | .param n, acc => acc ++ " lp," ++ n

/-- Append the postfix tokens of `e`; `lean` gives the Lean name of a constant. -/
def serExpr (lean : Name → String) (e : Expr) (acc : String) : String :=
  go (e.depth + 1) e acc
where
  go : Nat → Expr → String → String
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
      match e with
      | .bvar i => acc ++ s!" v,{i}"
      | .fvar _ => acc
      | .const n ls => ls.foldl (fun acc l => serLevel l acc) acc ++ s!" c,{ls.length},{lean n}"
      | .app f a => go fuel a (go fuel f acc) ++ " a"
      | .lam n t b => go fuel b (go fuel t acc) ++ " f," ++ n
      | .pi n t b => go fuel b (go fuel t acc) ++ " p," ++ n
      | .letE n t v b => go fuel b (go fuel v (go fuel t acc)) ++ " l," ++ n
      | .sort l => serLevel l acc ++ " s"
      | .natLit n => acc ++ " n," ++ natToDecimal n
      | .strLit _ => acc

/-! ### Commands -/

/-- One exported command, as the loader reads it. -/
structure Line where
  word : String
  bound : Bool
  pos : Pos
  disp : String
  declared : List String
  leanNames : List String
  lps : List Name
  extra : String := ""
  terms : List Expr

structure State where
  /-- The file's names bound to Lean's own constants: file name, Lean name. -/
  bound : List (Name × String) := []
  lines : Array String := #[]

def State.isBound (st : State) (n : Name) : Bool := (st.bound.lookup n).isSome

def State.leanName (st : State) (n : Name) : String :=
  (st.bound.lookup n).getD ("Pirx." ++ n)

def State.emit (st : State) (l : Line) : State :=
  let ts := l.terms.foldl (fun acc e => serExpr st.leanName e acc) ""
  let fields := [l.word, if l.bound then "bound" else "lean", s!"{l.pos.line}:{l.pos.col}",
    l.disp, " ".intercalate l.declared, " ".intercalate l.leanNames,
    " ".intercalate l.lps, l.extra, ts]
  { st with lines := st.lines.push ("\t".intercalate fields) }

/-- An inductive declaration as read: parameters, type after them, and
constructors with their types after the parameters. -/
structure Ind where
  name : Name
  lps : List Name
  params : List (Name × Expr)
  type : Expr
  ctors : List (Name × Expr)

def withParams (ps : List (Name × Expr)) (body : Expr) : Expr :=
  ps.foldr (fun (n, t) b => .pi n t b) body

def readInductive (natOk : Bool) (p : Pos) (args : List SExp) : R Ind := do
  let (nm, ls, ps, ty, ctors) ← match args with
    | nm :: ls :: ps :: ty :: ctors => pure (nm, ls, ps, ty, ctors)
    | _ => throw (p, "malformed `inductive`: expected (inductive NAME (LEVELS) (PARAMS) TYPE (CTOR CTYPE) ...)")
  let name ← nameOf "name" nm
  let lps ← levelParamsOf ls
  let c : TermCtx := { lps, natOk, strOk := false }
  let pItems ← match ps with
    | .list _ items => pure items
    | s => throw (s.pos, "expected a list of parameters ((NAME type) ...)")
  let mut scope : List Name := []
  let mut params : Array (Name × Expr) := #[]
  for it in pItems do
    match it with
    | .list _ [x, t] =>
      let n ← nameOf "parameter name" x
      params := params.push (n, ← term c (maxNesting + 1) scope t)
      scope := n :: scope
    | s => throw (s.pos, "malformed parameter: expected (NAME type)")
  let type ← term c (maxNesting + 1) scope ty
  let mut cs : Array (Name × Expr) := #[]
  for ct in ctors do
    match ct with
    | .list _ [cn, cty] =>
      let n ← nameOf "constructor name" cn
      cs := cs.push (n, ← term c (maxNesting + 1) scope cty)
    | s => throw (s.pos, "malformed constructor: expected (NAME type)")
  return { name, lps, params := params.toList, type, ctors := cs.toList }

def Ind.sameAs (a b : Ind) : Bool :=
  a.name == b.name && a.lps == b.lps &&
  a.params.length == b.params.length && (a.params.zip b.params).all (fun ((_, x), (_, y)) => x.eqv y) &&
  a.type.eqv b.type &&
  a.ctors.length == b.ctors.length &&
  (a.ctors.zip b.ctors).all (fun ((m, x), (n, y)) => m == n && x.eqv y)

/-- The standard form of a bound inductive type, read from its text. -/
def standard (src : String) : Option Ind :=
  match Pirx.Kernel.Text.parse src with
  | .ok #[.list p (_ :: args)] => (readInductive false p args).toOption
  | _ => none

def stdNat : String := "(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))"
def stdBool : String := "(inductive Bool () () Type (Bool.false Bool) (Bool.true Bool))"
def stdEq (u : Name) : String :=
  s!"(inductive Eq ({u}) ((A (sort {u})) (a A)) (-> A Prop) (Eq.refl ((@ Eq {u}) A a a)))"

def natBinary : List Name :=
  ["Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.pow", "Nat.gcd", "Nat.land",
   "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight"]

def arrow2 (a b c : Expr) : Expr := .pi "_" a (.pi "_" b c)

/-- If the inductive declaration is one of the bound ones in exactly the
standard form, the names it binds. -/
def boundInductive (d : Ind) : Option (List Name) :=
  let is (src : String) := (standard src).any d.sameAs
  if d.name == "Nat" && is stdNat then some ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]
  else if d.name == "Bool" && is stdBool then some ["Bool", "Bool.false", "Bool.true", "Bool.rec"]
  else if d.name == "Eq" && (match d.lps with | [u] => is (stdEq u) | _ => false) then
    some ["Eq", "Eq.refl", "Eq.rec"]
  else none

/-- Whether a declaration `(WORD NAME (LEVELS) TYPE ...)` is a bound
arithmetic function. -/
def boundArith (st : State) (word : String) (name : Name) (lps : List Name) (type : Expr) : Bool :=
  let nat : Expr := .const "Nat" []
  (word == "axiom" || word == "def" || word == "opaque") && lps.isEmpty &&
  st.isBound "Nat" &&
  ((natBinary.contains name && type.eqv (arrow2 nat nat nat)) ||
   ((name == "Nat.beq" || name == "Nat.ble") && st.isBound "Bool" &&
     type.eqv (arrow2 nat nat (.const "Bool" []))))

def quotNames : List Name := ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

def command (st : State) : SExp → R State
  | .list p (.atom q cmd :: args) => do
    let natOk := st.isBound "Nat"
    let tc (lps : List Name) : TermCtx := { lps, natOk, strOk := false }
    let skipped (lps : List Name) : TermCtx := { lps, natOk := true, strOk := true }
    let check (n : Nat) : R (List Name × List SExp) := do
      match args with
      | ls :: rest =>
        if rest.length != n then throw (p, s!"malformed `{cmd}`: expected {n} arguments after the level parameters")
        return (← levelParamsOf ls, rest)
      | [] => throw (p, s!"malformed `{cmd}`: expected the level parameters")
    let decl (hasValue : Bool) : R State := do
      let (nm, ls, ty, val?) ← match args, hasValue with
        | [n, ls, t], false => pure (n, ls, t, none)
        | [n, ls, t, v], true => pure (n, ls, t, some v)
        | _, _ =>
          throw (p, s!"malformed `{cmd}`: expected ({cmd} NAME (LEVELS) TYPE{if hasValue then " VALUE" else ""})")
      let name ← nameOf "name" nm
      let lps ← levelParamsOf ls
      let type ← term (tc lps) (maxNesting + 1) [] ty
      if boundArith st cmd name lps type then
        -- the value is not exported: only its shape is checked
        discard <| val?.mapM (term (skipped lps) (maxNesting + 1) [])
        let st := { st with bound := st.bound ++ [(name, name)] }
        return st.emit (.mk cmd true p name [name] [] lps "" [])
      let value? ← val?.mapM (term (tc lps) (maxNesting + 1) [])
      return st.emit (.mk cmd false p name [name] ["Pirx." ++ name] lps "" (type :: value?.toList))
    let checkCmd : R State := do
      let (lps, xs) ← check 2
      let a ← term (tc lps) (maxNesting + 1) [] xs[0]!
      let b ← term (tc lps) (maxNesting + 1) [] xs[1]!
      return st.emit (.mk cmd false p "-" [] [] lps "" [a, b])
    match cmd with
    | "axiom" => decl false
    | "def" | "theorem" | "opaque" => decl true
    | "check-type" | "check-eq" | "check-neq" => checkCmd
    | "check-level-eq" | "check-level-neq" | "check-level-le" | "check-level-nle" => do
      let (lps, xs) ← check 2
      for x in xs do discard <| elabLevel lps (maxNesting + 1) x
      return st
    | "nf" | "type" => do
      let (lps, xs) ← check 1
      discard <| term (skipped lps) (maxNesting + 1) [] xs[0]!
      return st
    | "quot" => do
      if !args.isEmpty then throw (p, "malformed `quot`: expected (quot)")
      if !st.isBound "Eq" then
        throw (p, "cannot export `(quot)`: `Eq` is not bound to Lean's `Eq` at this point")
      let st := { st with bound := st.bound ++ quotNames.map fun n => (n, n) }
      return st.emit (.mk cmd true p "-" quotNames [] [] "" [])
    | "inductive" => do
      let d ← readInductive natOk p args
      let declared := d.name :: d.ctors.map (·.1) ++ [d.name ++ ".rec"]
      match boundInductive d with
      | some names =>
        let st := { st with bound := st.bound ++ names.map fun n => (n, n) }
        return st.emit (.mk cmd true p d.name declared [] d.lps "" [])
      | none =>
        let leanNames := (d.name :: d.ctors.map (·.1)).map ("Pirx." ++ ·)
        let terms := withParams d.params d.type :: d.ctors.map fun (_, t) => withParams d.params t
        -- inside its own constructor types the type being declared is the
        -- new constant, never a bound one
        let st' := { st with bound := st.bound.filter (·.1 != d.name) }
        let st' := st'.emit (.mk cmd false p d.name declared leanNames d.lps (toString d.params.length) terms)
        return { st' with bound := st.bound }
    | _ => throw (q, s!"unknown command `{cmd}`")
  | s => throw (s.pos, "expected a command: (NAME ...)")

/-- The Lean script for a kernel file, or the first error the exporter
reports itself. -/
def exportLean (src : String) : R String := do
  let cmds ← Pirx.Kernel.Text.parse src
  let mut st : State := {}
  for c in cmds do
    st ← command st c
  let data := String.join (st.lines.toList.map (· ++ "\n"))
  return loaderSource ++ "\ndef PirxExport.data : String := r#\"" ++ data ++ "\"#\n\n" ++
    "run_cmd PirxExport.main PirxExport.data\n"

end Pirx.Export
