/-
Interpreter: translation of checked kernel declarations to `Code`
(docs/run.md, "What runs").

Each declaration is translated once, on first reference. Erasure uses the
kernel's own type inference: a binder or an argument is dropped when its type
is a type former's type (`Type`, `Type -> Type`, ...) or a proposition. A
recursor application becomes a `case` whose minor premises are evaluated only
when chosen and whose induction hypotheses are suspended calls. Constants with
a native meaning (docs/run.md) become native operations.
-/
import Pirx.Kernel
import Pirx.Run.Prim

namespace Pirx.Run

open Pirx.Kernel
open Pirx.Kernel.TC

/-- One module-level constant of the run. -/
structure GlobalDef where
  name : String
  code : Code := .fail "not translated"
  deriving Inhabited

structure TrSt where
  ids : Std.HashMap String Nat := {}
  globals : Array GlobalDef := #[]
  todo : Array Nat := #[]
  /-- Relevance of each field of a constructor. -/
  ctorRel : Std.HashMap String (Array Bool) := {}
  /-- Per-declaration cache of `irrelevantType`. -/
  irrCache : Std.HashMap Expr Bool := {}
  /-- Generic constants: the number of leading type parameters that are
  dropped (see `genericPrefix`). -/
  dropN : Std.HashMap String Nat := {}

abbrev TM := StateT TrSt TC

def trErr {α : Type} (msg : String) : TM α := throw (.other msg)

/-- A type whose values are types (`Type`, `Type -> Type`, ...). -/
partial def isTypeFormerType (m : Methods) (t : Expr) : TC Bool := do
  match ← m.whnf t with
  | .sort _ => return true
  | .pi n d b =>
    let x ← mkLocal n d
    isTypeFormerType m (b.instantiate1 x)
  | _ => return false

/-- A proposition: its values are proofs. -/
def isPropType (m : Methods) (t : Expr) : TC Bool := do
  match ← m.whnf (← m.inferType t true) with
  | .sort l => isZeroLevel l
  | _ => return false

/-- Values of this type are erased. -/
def irrelevantType (m : Methods) (t : Expr) : TM Bool := do
  if !t.hasFVar then
    if let some b := (← get).irrCache[t]? then return b
  let r ← (isTypeFormerType m t : TC Bool) <||> (isPropType m t : TC Bool)
  if !t.hasFVar then modify fun s => { s with irrCache := s.irrCache.insert t r }
  return r

/-- Walk a function type over the given arguments: for each argument, its
domain and whether it is relevant. Stops early when the type is not a
function type (an error for the caller). -/
def walkArgs (m : Methods) (ty : Expr) (args : Array Expr) : TM (Array (Expr × Bool)) := do
  let mut ty := ty
  let mut out : Array (Expr × Bool) := #[]
  for a in args do
    let t ← if ty.isPi then pure ty else (m.whnf ty : TC Expr)
    match t with
    | .pi _ d b =>
      let rel := !(← irrelevantType m d)
      out := out.push (d, rel)
      ty := b.instantiate1 a
    | _ => trErr "an application of something that is not a function"
  return out

/-- Number of leading function binders of a (closed) type, with their
relevance. -/
partial def binderRelevance (m : Methods) (ty : Expr) : TM (Array Bool) := do
  let rec go (t : Expr) (acc : Array Bool) : TM (Array Bool) := do
    match ← (m.whnf t : TC Expr) with
    | .pi n d b =>
      let rel := !(← irrelevantType m d)
      let x ← (mkLocal n d : TC Expr)
      go (b.instantiate1 x) (acc.push rel)
    | _ => return acc
  go ty #[]

/-- Relevance of each field of constructor `cv`. -/
def ctorFieldRel (m : Methods) (cv : ConstructorVal) : TM (Array Bool) := do
  if let some r := (← get).ctorRel[cv.name]? then return r
  let all ← binderRelevance m cv.type
  let r := all.extract cv.numParams (cv.numParams + cv.numFields)
  modify fun s => { s with ctorRel := s.ctorRel.insert cv.name r }
  return r

/-- A one-constructor type without indices or recursion whose constructor
has exactly one relevant field: represented by that field. -/
def newtypeField? (m : Methods) (iv : InductiveVal) : TM (Option Nat) := do
  if iv.inProp || iv.isRec || iv.numIndices != 0 then return none
  let [c] := iv.ctors | return none
  let some cv := (← (env : TC Environment)).findCtor? c | return none
  let rel ← ctorFieldRel m cv
  let idxs := (List.range rel.size).filter fun i => rel[i]!
  match idxs with
  | [i] => return some i
  | _ => return none

/-- The fields that get an induction hypothesis, in order, read from the ι
rule `fn ps motive minors fs => minor fs ihs`. -/
def recFieldsOf (rv : RecursorVal) (rule : RecursorRule) : TM (Array Nat) := do
  let nb := rv.numParams + 1 + rv.numMinors + rule.numFields
  let (body, k) := consumeLambdas rule.rhs nb
  if k != nb then trErr s!"unexpected rule of `{rv.name}`"
  let args := body.getAppArgs
  let ihs := args.extract rule.numFields args.size
  let mut out : Array Nat := #[]
  for ih in ihs do
    match ih.getAppArgs.back? with
    | some (.bvar j) =>
      if j < rule.numFields then out := out.push (rule.numFields - 1 - j)
      else trErr s!"unexpected induction hypothesis in `{rv.name}`"
    | _ => trErr s!"recursion through a function field (`{rv.name}`) cannot run"
  return out

/-- The global index of a constant, registering it for translation. -/
def globalId (n : String) : TM Nat := do
  match (← get).ids[n]? with
  | some i => return i
  | none =>
    let s ← get
    let i := s.globals.size
    set { s with ids := s.ids.insert n i, globals := s.globals.push { name := n }, todo := s.todo.push i }
    return i

def boolCase : CaseInfo :=
  { kind := .ctor, numFields := #[0, 0], recFields := #[#[], #[]], masks := #[#[], #[]], name := "Bool.rec" }

/-- `fn x => e x` for a term of function type. -/
def etaExpand (m : Methods) (e : Expr) : TM Expr := do
  let ty ← (m.whnf (← m.inferType e true) : TC Expr)
  match ty with
  | .pi n d _ => return .lam n d (.app (e.liftLooseBVars 0 1) (.bvar 0))
  | _ => trErr "cannot expand a partial application"

/-- An open binder: its free variable, whether it has a run-time slot, and
whether its value is relevant. Every function binder has a slot (an erased
argument is passed as `erased`); a `let` of a type or proof has none. -/
structure Binder where
  fvar : Nat
  slot : Bool
  rel : Bool
  deriving Inhabited

/-- The run-time index of a local variable, or `none` when it is erased. -/
def localIndex (ctx : Array Binder) (id : Nat) : TM (Option Nat) := do
  let mut k := 0
  for i in [0:ctx.size] do
    let b := ctx[ctx.size - 1 - i]!
    if b.fvar == id then return if b.rel && b.slot then some k else none
    if b.slot then k := k + 1
  trErr s!"unknown local variable {id}"

/-- A definition whose value is `fn (a1: T1) ... (ak: Tk) => body`, where
each `Ti` is a type former's type and `body` is not a function: a generic
constant (`empty : List a := Nil`). Its type parameters are dropped, so it is
evaluated once like any constant. Returns `k` (0 for anything else). -/
def genericPrefix (m : Methods) (value : Expr) : TM Nat := do
  let mut e := value
  let mut k := 0
  repeat
    match e with
    | .lam n d b =>
      if !(← (isTypeFormerType m d : TC Bool)) then return 0
      let x ← (mkLocal n d : TC Expr)
      e := b.instantiate1 x
      k := k + 1
    | _ => break
  return k

def dropOf (m : Methods) (c : String) : TM Nat := do
  if let some k := (← get).dropN[c]? then return k
  let k ← match (← (env : TC Environment)).find? c with
    | some (.defnInfo v) => genericPrefix m v.value
    | _ => pure 0
  modify fun s => { s with dropN := s.dropN.insert c k }
  return k

mutual

/-- Translate a relevant term; `ctx` lists the open binders (free variable,
relevant), outermost first. -/
partial def tr (m : Methods) (e : Expr) (ctx : Array Binder) : TM Code := do
  match e with
  | .fvar id =>
    match ← localIndex ctx id with
    | some i => return .var i
    | none => return .erased
  | .bvar _ => trErr "loose bound variable"
  | .sort _ | .pi .. => return .erased
  | .natLit n => return .natLit n
  | .strLit s => return .strLit s
  | .lam .. =>
    let mut e := e
    let mut ctx := ctx
    let mut k := 0
    repeat
      match e with
      | .lam n d b =>
        let rel := !(← irrelevantType m d)
        let x ← (mkLocal n d : TC Expr)
        ctx := ctx.push { fvar := fvarId! x, slot := true, rel }
        k := k + 1
        e := b.instantiate1 x
      | _ => break
    let body ← tr m e ctx
    return .lam k body
  | .letE n t v b =>
    let rel := !(← irrelevantType m t)
    let x ← (mkLocal n t (some v) : TC Expr)
    let body ← tr m (b.instantiate1 x) (ctx.push { fvar := fvarId! x, slot := rel, rel })
    if rel then return .letE (← tr m v ctx) body
    return body
  | .app .. | .const .. => trApp m e ctx

/-- The arguments of `head args` from position `start` on, translated; a
type or proof is passed as `erased`. -/
partial def trArgs (m : Methods) (headTy : Expr) (args : Array Expr) (ctx : Array Binder)
    (start : Nat := 0) : TM (Array Code) := do
  let w ← walkArgs m headTy args
  let mut out : Array Code := #[]
  for i in [start:args.size] do
    if w[i]!.2 then out := out.push (← tr m args[i]! ctx)
    else out := out.push .erased
  return out

/-- Only the relevant arguments (for native operations). -/
partial def trRelArgs (m : Methods) (headTy : Expr) (args : Array Expr) (ctx : Array Binder) :
    TM (Array Code) := do
  let w ← walkArgs m headTy args
  let mut out : Array Code := #[]
  for i in [0:args.size] do
    if w[i]!.2 then out := out.push (← tr m args[i]! ctx)
  return out

partial def mkApp (f : Code) (args : Array Code) : Code :=
  if args.isEmpty then f else .app f args

partial def trApp (m : Methods) (e : Expr) (ctx : Array Binder) : TM Code := do
  let head := e.getAppFn
  let args := e.getAppArgs
  match head with
  | .const c ls =>
    let envv ← (env : TC Environment)
    let some ci := envv.find? c | trErr s!"unknown constant `{c}`"
    let cty := ci.type.instantiateLevelParams ci.levelParams ls
    -- `and`, `or`: the second operand only when the first does not decide
    if (c == "Bool.and" || c == "Bool.or") && args.size == 2 then
      let a ← tr m args[0]! ctx
      let b ← tr m args[1]! ctx
      let minors := if c == "Bool.and" then #[.ctor 0 #[], b] else #[b, .ctor 1 #[]]
      return .case boolCase a minors
    match ci with
    | .ctorInfo cv =>
      let need := cv.numParams + cv.numFields
      if args.size < need then return ← tr m (← etaExpand m e) ctx
      let extra ← if args.size > need then trArgs m cty args ctx need else pure #[]
      if cv.induct == "Nat" && envv.natUnary then
        if cv.cidx == 0 then return mkApp (.natLit 0) extra
        return mkApp (.prim .natSucc #[← tr m args[cv.numParams]! ctx]) extra
      let some iv := envv.findInduct? cv.induct | trErr s!"unknown type `{cv.induct}`"
      if iv.inProp then return .erased
      let rel ← ctorFieldRel m cv
      if let some i ← newtypeField? m iv then
        return mkApp (← tr m args[cv.numParams + i]! ctx) extra
      let mut fs : Array Code := #[]
      for i in [0:cv.numFields] do
        if rel[i]! then fs := fs.push (← tr m args[cv.numParams + i]! ctx)
        else fs := fs.push .erased
      return mkApp (.ctor cv.cidx fs) extra
    | .recInfo rv => trRec m rv cty e ctx
    | _ =>
      if let some op := nativeOf? c then
        let rel ← binderRelevance m cty
        if (rel.filter id).size == op.arity then
          if args.size < rel.size then return ← tr m (← etaExpand m e) ctx
          let as ← trRelArgs m cty (args.extract 0 rel.size) ctx
          let extra ← trArgs m cty args ctx rel.size
          return mkApp (.prim op as) extra
      match ci with
      | .defnInfo _ | .opaqueInfo _ =>
        if ← irrelevantType m cty then return .erased
        let k ← dropOf m c
        if args.size < k then return ← tr m (← etaExpand m e) ctx
        let g ← globalId c
        return mkApp (.global g) (← trArgs m cty args ctx k)
      | .thmInfo _ | .inductInfo _ => return .erased
      | .axiomInfo _ =>
        if ← irrelevantType m cty then return .erased
        return .fail s!"the axiom `{c}` has no meaning at run time"
      | _ => return .fail s!"`{c}` cannot run"
  | _ =>
    let f ← tr m head ctx
    let hty ← (m.inferType head true : TC Expr)
    return mkApp f (← trArgs m hty args ctx)

/-- `T.rec params motive minors indices major extra`. -/
partial def trRec (m : Methods) (rv : RecursorVal) (cty : Expr) (e : Expr) (ctx : Array Binder) :
    TM Code := do
  let args := e.getAppArgs
  let majorIdx := rv.majorIdx
  if args.size ≤ majorIdx then return ← tr m (← etaExpand m e) ctx
  let envv ← (env : TC Environment)
  let some iv := envv.findInduct? rv.induct | trErr s!"unknown type `{rv.induct}`"
  let w ← walkArgs m cty args
  let mut numFields : Array Nat := #[]
  let mut recFields : Array (Array Nat) := #[]
  for rule in rv.rules do
    numFields := numFields.push rule.numFields
    recFields := recFields.push (← recFieldsOf rv rule)
  -- a minor premise takes every field and every induction hypothesis
  let mut masks : Array (Array Bool) := #[]
  for i in [0:rv.numMinors] do
    masks := masks.push (Array.replicate (numFields[i]! + recFields[i]!.size) true)
  let kind : CaseKind ←
    if rv.induct == "Nat" && envv.natUnary then pure .nat
    else if iv.inProp then
      match iv.ctors with
      | [] => pure .absurd
      | [_] => pure .propK
      | _ => trErr s!"`{rv.name}` eliminates a proof into data"
    else match ← newtypeField? m iv with
      | some i => pure (.newtype i)
      | none => pure .ctor
  let info : CaseInfo := { kind, numFields, recFields, masks, name := rv.name }
  let major ← match kind with
    | .propK | .absurd => pure Code.erased
    | _ => tr m args[majorIdx]! ctx
  let mut minors : Array Code := #[]
  for i in [0:rv.numMinors] do
    minors := minors.push (← tr m args[rv.numParams + 1 + i]! ctx)
  let mut extra : Array Code := #[]
  for i in [majorIdx + 1:args.size] do
    if w[i]!.2 then extra := extra.push (← tr m args[i]! ctx)
    else extra := extra.push .erased
  return mkApp (.case info major minors) extra

end

/-- Translate the value of the constant `n` (a `partial` definition runs its
`.body`). -/
def trConstant (m : Methods) (n : String) : TM Code := do
  let envv ← (env : TC Environment)
  let some ci := envv.find? n | trErr s!"unknown constant `{n}`"
  let (ty, value) ← match ci with
    | .defnInfo v => pure (v.type, v.value)
    | .opaqueInfo v =>
      match envv.find? (n ++ ".body") with
      | some (.defnInfo b) => pure (b.type, b.value)
      | some (.thmInfo b) => pure (b.type, b.value)
      | _ => pure (v.type, v.value)
    | .thmInfo v => pure (v.type, v.value)
    | _ => trErr s!"`{n}` has no value"
  if ← irrelevantType m ty then return .erased
  if let .defnInfo _ := ci then
    let k ← dropOf m n
    if k > 0 then
      -- a generic constant: its type parameters have no slot
      let mut e := value
      let mut ctx : Array Binder := #[]
      for _ in [0:k] do
        match e with
        | .lam nm d b =>
          let x ← (mkLocal nm d : TC Expr)
          ctx := ctx.push { fvar := fvarId! x, slot := false, rel := false }
          e := b.instantiate1 x
        | _ => trErr "bad generic constant"
      if !e.isLambda then return ← tr m e ctx
      modify fun s => { s with dropN := s.dropN.insert n 0 }
  tr m value #[]

/-- Larger budgets than the checker's: translation infers the types of many
subterms of one declaration. -/
def trLimits : Limits := { maxSteps := 2_000_000_000, maxSize := 400_000_000 }

/-- Translate `root` and everything it reaches. -/
def translateAll (envv : Environment) (root : String) : Except String (Nat × Array GlobalDef) := do
  let mut st : TrSt := {}
  let (rootId, st') ← match TC.run envv [] (fun _ => (globalId root).run st) (limits := trLimits) with
    | .ok r => pure r
    | .error e => throw (Pirx.Kernel.Text.errorMessage e)
  st := st'
  let mut guard := 0
  while !st.todo.isEmpty do
    guard := guard + 1
    if guard > 10000000 then throw "too many constants"
    let id := st.todo.back!
    st := { st with todo := st.todo.pop, irrCache := {} }
    let name := st.globals[id]!.name
    match TC.run envv [] (fun m => (trConstant m name).run st) (limits := trLimits) with
    | .ok (code, st2) =>
      st := { st2 with globals := st2.globals.modify id fun g => { g with code } }
    | .error e => throw s!"cannot translate `{name}`: {Pirx.Kernel.Text.errorMessage e}"
  return (rootId, st.globals)

end Pirx.Run
