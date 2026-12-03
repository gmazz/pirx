/-
The checker monad and reduction: weak head normal form (β, ζ, δ, ι with
K-like reduction and literal major premises, `Quot.lift`, literal arithmetic)
and the full normal form used by `nf`. Part of the trusted kernel.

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

/-- `a ≤ b` for every value of the parameters. -/
def isLevelLeq (a b : Level) : TC Bool := do
  tick (Level.compareCost a b)
  match Level.leq? a b with
  | some r => return r
  | none => throw .levelTooComplex

end TC

open TC

/-! ### Weak head normal form -/

/-- Number of leading abstractions of `e`, at most `max`, and the body below
them. -/
def consumeLambdas : Expr → Nat → Expr × Nat
  | .lam _ _ b, max + 1 => let (body, k) := consumeLambdas b max; (body, k + 1)
  | e, _ => (e, 0)

/-! ### Literals -/

def natZero : Expr := .const "Nat.zero" []
def natSucc : Expr := .const "Nat.succ" []

/-- The value of a literal, or of `Nat.zero` when literals are unary. -/
def natValue? (env : Environment) : Expr → Option Nat
  | .natLit n => some n
  | .const "Nat.zero" [] => if env.natUnary then some 0 else none
  | _ => none

/-- The constructor form of a literal; the predecessor stays a literal, so
nothing is expanded eagerly. -/
def natLitToCtor : Nat → Expr
  | 0 => natZero
  | n + 1 => .app natSucc (.natLit n)

/-- `n` as the predecessor of a successor: a literal above 0 or
`Nat.succ x` (only when literals are unary). -/
def natPred? (env : Environment) : Expr → Option Expr
  | .natLit (n + 1) => if env.natUnary then some (.natLit n) else none
  | .app (.const "Nat.succ" []) x => if env.natUnary then some x else none
  | _ => none

/-- No literal arithmetic may produce a number of more bits than this (the
result would be refused as too large rather than computed). -/
def maxNatBits : Nat := 1 <<< 26

/-- `Nat.pow` with a larger exponent does not compute. -/
def maxPowExponent : Nat := 16_777_216

def boolLit (b : Bool) : Expr := .const (if b then "Bool.true" else "Bool.false") []

def numBits (n : Nat) : Nat := n.log2 + 1

/-- Compute `op x y`; `none` when it does not compute (`Nat.pow` with a too
large exponent). Results above `maxNatBits` are an error, not a hang. -/
def computeNatOp (op : NatOp) (x y : Nat) : TC (Option Expr) := do
  let bx := numBits x
  let by_ := numBits y
  let est : Nat := match op with
    | .add => Nat.max bx by_ + 1
    | .mul => bx + by_
    | .pow => if x ≤ 1 then 1 else bx * y
    | .shiftLeft => if x == 0 then 1 else bx + y
    | _ => Nat.max bx by_
  if op == .pow && y > maxPowExponent then return none
  if est > maxNatBits then throw .termTooLarge
  tick (1 + est / 64)
  let r : Expr := match op with
    | .add => .natLit (x + y)
    | .sub => .natLit (x - y)
    | .mul => .natLit (x * y)
    | .div => .natLit (x / y)  -- `x / 0 = 0`
    | .mod => .natLit (x % y)  -- `x % 0 = x`
    | .pow => .natLit (x ^ y)
    | .gcd => .natLit (Nat.gcd x y)
    | .land => .natLit (x &&& y)
    | .lor => .natLit (x ||| y)
    | .xor => .natLit (x ^^^ y)
    | .shiftLeft => .natLit (if x == 0 then 0 else x <<< y)
    | .shiftRight => .natLit (x >>> y)
    | .beq => boolLit (x == y)
    | .ble => boolLit (decide (x ≤ y))
  return some r

/-- Literal arithmetic: `Nat.succ n` and the registered operations applied to
two arguments whose weak head normal forms are literals. -/
def reduceNat (m : Methods) (e : Expr) : TC (Option Expr) := do
  match e with
  | .app (.const "Nat.succ" []) a =>
    let env ← env
    if !env.natUnary then return none
    match natValue? env (← m.whnf a) with
    | some n => tick; return some (.natLit (n + 1))
    | none => return none
  | .app (.app (.const f []) a) b =>
    let env ← env
    let some op := env.natOp? f | return none
    let some x := natValue? env (← m.whnf a) | return none
    let some y := natValue? env (← m.whnf b) | return none
    computeNatOp op x y
  | _ => return none

/-! ### ι and quotient reduction -/

/-- K-like reduction: for a recursor of a `Prop` type with one constructor
without fields, a major premise whose type is `≡` to the type of the
constructor applied to the parameters becomes that constructor. -/
def toCtorWhenK (m : Methods) (rv : RecursorVal) (major : Expr) : TC Expr := do
  let ty ← m.whnf (← m.inferType major true)
  let .const I ls := ty.getAppFn | return major
  if I != rv.induct then return major
  let some iv := (← env).findInduct? I | return major
  let [c] := iv.ctors | return major
  let tyArgs := ty.getAppArgs
  if tyArgs.size != iv.numParams + iv.numIndices then return major
  let newCtor := Expr.mkAppRange (.const c ls) 0 iv.numParams tyArgs
  let newTy ← m.inferType newCtor true
  if ← m.isDefEq ty newTy then return newCtor else return major

/-- ι: `rec ps motive minors is (C ps' fs) extra ≡ minor_C fs ihs extra`. The
major premise is reduced to weak head normal form first; a literal is read as
`Nat.zero` or `Nat.succ n`. -/
def reduceRec (m : Methods) (rv : RecursorVal) (ls : List Level) (e : Expr) : TC (Option Expr) := do
  let args := e.getAppArgs
  let majorIdx := rv.majorIdx
  if args.size ≤ majorIdx then return none
  if ls.length != rv.levelParams.length then return none
  let mut major := args[majorIdx]!
  if rv.k then major ← toCtorWhenK m rv major
  major ← m.whnf major
  if let .natLit n := major then
    if (← env).natUnary && rv.induct == "Nat" then major := natLitToCtor n
    else return none
  let .const cn _ := major.getAppFn | return none
  let some rule := rv.rules.find? (·.ctor == cn) | return none
  let majorArgs := major.getAppArgs
  if majorArgs.size != rv.numParams + rule.numFields then return none
  guardLevels ls
  let rhs := rule.rhs.instantiateLevelParams rv.levelParams ls
  chargeFor rhs
  let rhs := rhs.mkAppRange 0 (rv.numParams + 1 + rv.numMinors) args
  let rhs := rhs.mkAppRange rv.numParams majorArgs.size majorArgs
  let rhs := rhs.mkAppRange (majorIdx + 1) args.size args
  return some (← guardTerm rhs)

/-- `Quot.lift A r B f h (Quot.mk A r a) extra ≡ f a extra`. -/
def reduceQuotLift (m : Methods) (e : Expr) : TC (Option Expr) := do
  let args := e.getAppArgs
  if args.size ≤ 5 then return none
  let mk ← m.whnf args[5]!
  let .const mkName _ := mk.getAppFn | return none
  let some (.quotInfo qv) := (← env).find? mkName | return none
  if qv.kind != .ctor then return none
  match mk with
  | .app mkFn a =>
    if mkFn.getAppNumArgs != 2 then return none
    return some (← guardTerm ((Expr.app args[3]! a).mkAppRange 6 args.size args))
  | _ => return none

/-- The reduction of an application whose head is the constant `n`, when it
is a recursor or `Quot.lift`. -/
def reduceConstApp (m : Methods) (n : Name) (ls : List Level) (e : Expr) : TC (Option Expr) := do
  match (← env).find? n with
  | some (.recInfo rv) => reduceRec m rv ls e
  | some (.quotInfo qv) => if qv.kind == .lift then reduceQuotLift m e else return none
  | _ => return none

/-- Weak head normal form without δ: β, ζ (also of let-bound local
variables), ι (with K-like reduction and literal major premises) and
`Quot.lift`. The major premise of ι is reduced with full `whnf` through `m`. -/
def whnfCore (m : Methods) (e : Expr) : TC Expr := do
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
      | .const n ls =>
        match ← reduceConstApp m n ls e with
        | some r => e := r
        | none => return e
      | _ => return e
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

/-- Weak head normal form: `whnfCore`, then literal arithmetic, then δ (in
Lean's order). -/
def whnfImpl (m : Methods) (e : Expr) : TC Expr := do
  match e with
  | .sort .. | .pi .. | .lam .. | .natLit .. | .strLit .. => return e
  | _ => pure ()
  if let some r := (← get).whnfCache[e]? then return r
  let mut t := e
  for _ in [0:(← limits).maxSteps + 1] do
    t ← whnfCore m t
    if let some v ← reduceNat m t then
      modify fun s => { s with whnfCache := s.whnfCache.insert e v }
      return v
    match ← unfoldDefinition? t with
    | some t' => t := t'
    | none =>
      modify fun s => { s with whnfCache := s.whnfCache.insert e t }
      return t
  throw .outOfSteps

/-! ### Normal form (for `nf`) -/

/-- Weak head reduction everywhere, under binders and inside types; η is not
applied.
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
