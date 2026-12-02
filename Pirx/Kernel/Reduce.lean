/-
The checker monad and reduction: weak head normal form (β, ζ, δ) and the full
normal form used by `nf`. Part of the trusted kernel.

Termination without `partial`: the mutually recursive operations (`whnf`,
`inferType`, `isDefEq`) are reached through a `Methods` record. The record of
depth `n + 1` calls the record of depth `n` for every recursive call, and the
record of depth 0 fails, so recursion depth is bounded (`Infer.lean` ties the
knot). Loops are `for` loops over a bounded range, and every step is charged
to a budget held in the state; running out is an ordinary error.
-/
import Std.Data.HashSet
import Pirx.Kernel.Env

namespace Pirx.Kernel

/-- Resource limits of one kernel run. -/
structure Limits where
  /-- Total work units (reduction steps, inference and `≡` calls,
  substitution cost). -/
  maxSteps : Nat := 20_000_000
  /-- Largest term depth any operation may produce. -/
  maxDepth : Nat := 10_000
  /-- Largest tree size (sharing not counted) any operation may produce. -/
  maxSize : UInt64 := 4_000_000
  /-- Largest level depth that may be substituted for a level parameter. -/
  maxLevelDepth : Nat := 2_000
  /-- Nesting depth of the mutually recursive checker operations. -/
  maxRecDepth : Nat := 20_000
  deriving Inhabited

structure Ctx where
  env : Environment
  /-- The level parameters in scope. -/
  levelParams : List Name
  limits : Limits := {}

structure St where
  nextId : Nat := 0
  lctx : LocalContext := {}
  steps : Nat := 0
  inferCache : Std.HashMap Expr Expr := {}
  inferOnlyCache : Std.HashMap Expr Expr := {}
  whnfCache : Std.HashMap Expr Expr := {}
  eqvCache : Std.HashSet (Expr × Expr) := {}
  failCache : Std.HashSet (Expr × Expr) := {}

/-- The checker monad. The state survives an error, so the local context can
be reported with it. -/
abbrev TC := ReaderT Ctx (ExceptT KernelError (StateM St))

/-- The recursive operations, one record per recursion depth. -/
structure Methods where
  whnf : Expr → TC Expr
  /-- `inferType e inferOnly`: with `inferOnly` the term is trusted to be
  well typed and only its type is computed. -/
  inferType : Expr → Bool → TC Expr
  isDefEq : Expr → Expr → TC Bool

instance : Inhabited Methods :=
  ⟨{ whnf := fun _ => throw .recursionTooDeep,
     inferType := fun _ _ => throw .recursionTooDeep,
     isDefEq := fun _ _ => throw .recursionTooDeep }⟩

namespace TC

def limits : TC Limits := return (← read).limits
def env : TC Environment := return (← read).env

/-- Charge `n` work units to the budget. -/
def tick (n : Nat := 1) : TC Unit := do
  let s ← get
  let steps := s.steps + n
  if steps > (← limits).maxSteps then throw .outOfSteps
  set { s with steps := steps }

/-- Refuse a term that is too deep or too large for the next operations. -/
def guardTerm (e : Expr) : TC Expr := do
  let l ← limits
  if e.depth > l.maxDepth then throw .termTooDeep
  if e.size > l.maxSize then throw .termTooLarge
  return e

/-- Substitution cost: proportional to the tree size it may walk. -/
def chargeFor (e : Expr) : TC Unit := tick (1 + (e.size >>> 5).toNat)

def instantiateRev (e : Expr) (subst : Array Expr) : TC Expr := do
  if subst.isEmpty || !e.hasLooseBVars then return e
  chargeFor e
  guardTerm (e.instantiateRev subst)

def instantiate1 (e v : Expr) : TC Expr := instantiateRev e #[v]

def abstractFVars (e : Expr) (ids : Array Nat) : TC Expr := do
  if ids.isEmpty || !e.hasFVar then return e
  chargeFor e
  return e.abstractFVars ids

def getLocal (id : Nat) : TC LocalDecl := do
  match (← get).lctx[id]? with
  | some d => return d
  | none => throw (.unknownFVar id)

/-- Add a local variable (with a value for a `let`) and return it as a term. -/
def mkLocal (name : Name) (type : Expr) (value? : Option Expr := none) : TC Expr := do
  let s ← get
  let id := s.nextId
  set { s with nextId := id + 1, lctx := s.lctx.insert id { name, type, value? } }
  return .fvar id

def fvarId! : Expr → Nat
  | .fvar id => id
  | _ => 0

/-- Bind the local variables `fvars` (outermost first) around `body`: as
function types (`isPi`) or abstractions, and as `let` for let-variables. -/
def mkBinding (isPi : Bool) (fvars : Array Expr) (body : Expr) : TC Expr := do
  let ids := fvars.map fvarId!
  let mut r ← abstractFVars body ids
  for k in [0:ids.size] do
    let i := ids.size - 1 - k
    let d ← getLocal ids[i]!
    chargeFor d.type
    let ty := d.type.abstractRange ids i
    match d.value? with
    | some v =>
      chargeFor v
      r := .letE d.name ty (v.abstractRange ids i) r
    | none => r := if isPi then .pi d.name ty r else .lam d.name ty r
  guardTerm r

/-- Levels must use only the parameters in scope. -/
def checkLevel (l : Level) : TC Unit := do
  if l.depth > (← limits).maxLevelDepth then throw .termTooDeep
  let ps := (← read).levelParams
  for p in l.params do
    unless ps.contains p do throw (.undefinedLevelParam p)

/-- Level arguments substituted for parameters stay below the level depth
limit, so levels never grow without bound through unfolding. -/
def guardLevels (ls : List Level) : TC Unit := do
  let l ← limits
  for u in ls do
    if u.depth > l.maxLevelDepth then throw .termTooDeep

def getConst (n : Name) : TC ConstantInfo := do
  match (← env).find? n with
  | some c => return c
  | none => throw (.unknownConstant n)

def isDefEqLevel (a b : Level) : TC Bool := do
  tick (Level.compareCost a b)
  match Level.equiv? a b with
  | some r => return r
  | none => throw .levelTooComplex

def isDefEqLevels : List Level → List Level → TC Bool
  | [], [] => return true
  | a :: as, b :: bs => do
    if !(← isDefEqLevel a b) then return false
    isDefEqLevels as bs
  | _, _ => return false

/-- `l` is `0` for every value of the parameters. -/
def isZeroLevel (l : Level) : TC Bool := isDefEqLevel l .zero

end TC

open TC

/-! ### Weak head normal form -/

/-- Number of leading abstractions of `e`, at most `max`, and the body below
them. -/
def consumeLambdas : Expr → Nat → Expr × Nat
  | .lam _ _ b, max + 1 => let (body, k) := consumeLambdas b max; (body, k + 1)
  | e, _ => (e, 0)

/-- Weak head normal form without δ: β, ζ (also of let-bound local
variables). Round 2 adds recursor (ι) and quotient reduction at the marked
place, which is why it receives the recursive operations `_m`. -/
def whnfCore (_m : Methods) (e : Expr) : TC Expr := do
  let mut e := e
  for _ in [0:(← limits).maxSteps + 1] do
    tick
    match e with
    | .bvar _ => throw .looseBVar
    | .fvar id =>
      match (← getLocal id).value? with
      | some v => e := v
      | none => return e
    | .letE _ _ v b => e ← instantiate1 b v
    | .app .. =>
      let f := e.getAppFn
      match f with
      | .lam .. =>
        let args := e.getAppArgs
        let (body, k) := consumeLambdas f args.size
        let r ← instantiateRev body (args.extract 0 k)
        e ← guardTerm (r.mkAppRange k args.size args)
      | .letE _ _ v b =>
        e ← guardTerm ((← instantiate1 b v).mkAppN e.getAppArgs)
      | .fvar id =>
        match (← getLocal id).value? with
        | some v => e ← guardTerm (v.mkAppN e.getAppArgs)
        | none => return e
      | _ =>
        -- round 2: recursor (ι, K-like, record η) and `Quot.lift` / `Quot.ind`
        return e
    | _ => return e
  throw .outOfSteps

/-- Unfold the head constant of `e` once (δ), when it is a definition. -/
def unfoldDefinition? (e : Expr) : TC (Option Expr) := do
  match e.getAppFn with
  | .const n ls =>
    match (← env).find? n with
    | some (.defnInfo v) =>
      if v.levelParams.length != ls.length then return none
      guardLevels ls
      let val := v.value.instantiateLevelParams v.levelParams ls
      chargeFor val
      return some (← guardTerm (val.mkAppN e.getAppArgs))
    | _ => return none
  | _ => return none

/-- The definition at the head of `e`, if δ can unfold it. -/
def isDelta (e : Expr) : TC (Option ConstantInfo) := do
  match e.getAppFn with
  | .const n _ =>
    match (← env).find? n with
    | some c => return if c.unfoldHints?.isSome then some c else none
    | none => return none
  | _ => return none

/-- Weak head normal form: β, ζ, δ. Round 2 adds literal arithmetic before
δ, as Lean does. -/
def whnfImpl (m : Methods) (e : Expr) : TC Expr := do
  match e with
  | .sort .. | .pi .. | .lam .. | .natLit .. | .strLit .. => return e
  | _ => pure ()
  if let some r := (← get).whnfCache[e]? then return r
  let mut t := e
  for _ in [0:(← limits).maxSteps + 1] do
    t ← whnfCore m t
    match ← unfoldDefinition? t with
    | some t' => t := t'
    | none =>
      modify fun s => { s with whnfCache := s.whnfCache.insert e t }
      return t
  throw .outOfSteps

/-! ### Normal form (for `nf`) -/

/-- β, ζ and δ everywhere, under binders and inside types; η is not applied.
`fuel` bounds the nesting (terms are at most `maxDepth` deep). -/
def normalize (m : Methods) : Nat → Expr → TC Expr
  | 0, _ => throw .termTooDeep
  | fuel + 1, e => do
    tick
    let e ← m.whnf e
    match e with
    | .app .. =>
      let f := e.getAppFn
      let mut r ← normalize m fuel f
      for a in e.getAppArgs do
        r := .app r (← normalize m fuel a)
      guardTerm r
    | .lam n t b =>
      let t' ← normalize m fuel t
      let x ← mkLocal n t
      let b' ← normalize m fuel (← instantiate1 b x)
      guardTerm (.lam n t' (← abstractFVars b' #[fvarId! x]))
    | .pi n t b =>
      let t' ← normalize m fuel t
      let x ← mkLocal n t
      let b' ← normalize m fuel (← instantiate1 b x)
      guardTerm (.pi n t' (← abstractFVars b' #[fvarId! x]))
    | e => return e

end Pirx.Kernel
