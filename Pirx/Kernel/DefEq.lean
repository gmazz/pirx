/-
Definitional equality (docs/kernel.md section 4), following Lean 4's
`type_checker::is_def_eq_core`: a quick structural check, weak head normal
forms without δ, proof irrelevance, lazy δ (the definition with the greater
height unfolds first, with literal offsets and arithmetic tried at each step),
then congruence, η, record η and unit-like types. Results that hold are
cached. Part of the trusted kernel.
-/
import Pirx.Kernel.Reduce

namespace Pirx.Kernel

open TC

inductive LBool where
  | true | false | undef
  deriving BEq, Inhabited

def LBool.ofBool : Bool → LBool
  | .true => .true
  | .false => .false

def constLevels : Expr → List Level
  | .const _ ls => ls
  | _ => []

/-- Compare binders of the same kind pairwise (domains), then the bodies,
under fresh local variables. Structural on `t`. -/
def isDefEqBindingAux (m : Methods) (isPi : Bool) : Expr → Expr → Array Expr → TC Bool
  | t@(.lam _ d1 b1), s@(.lam n d2 b2), subst
  | t@(.pi _ d1 b1), s@(.pi n d2 b2), subst => do
    if t.isPi != isPi || s.isPi != isPi then
      return ← m.isDefEq (← instantiateRev t subst) (← instantiateRev s subst)
    let mut sDom? : Option Expr := none
    if !(d1 == d2) then
      let sd ← instantiateRev d2 subst
      let td ← instantiateRev d1 subst
      if !(← m.isDefEq td sd) then return false
      sDom? := some sd
    let x ←
      if b1.hasLooseBVars || b2.hasLooseBVars then do
        let sd ← match sDom? with
          | some sd => pure sd
          | none => instantiateRev d2 subst
        mkLocal n sd
      else pure Expr.prop  -- a placeholder: no body refers to it
    isDefEqBindingAux m isPi b1 b2 (subst.push x)
  | t, s, subst => do
    m.isDefEq (← instantiateRev t subst) (← instantiateRev s subst)

def isDefEqBinding (m : Methods) (t s : Expr) : TC Bool :=
  isDefEqBindingAux m t.isPi t s #[]

def quickIsDefEq (m : Methods) (t s : Expr) : TC LBool := do
  if t == s then return .true
  let st ← get
  if st.eqvCache.contains (t, s) || st.eqvCache.contains (s, t) then return .true
  match t, s with
  | .lam .., .lam .. | .pi .., .pi .. => return .ofBool (← isDefEqBinding m t s)
  | .sort a, .sort b => return .ofBool (← isDefEqLevel a b)
  | .natLit a, .natLit b => return .ofBool (a == b)
  | .strLit a, .strLit b => return .ofBool (a == b)
  | _, _ => return .undef

/-- `type` is a proposition: its type reduces to `Sort 0` (for every value of
the level parameters). -/
def isProp (m : Methods) (type : Expr) : TC Bool := do
  match ← m.whnf (← m.inferType type true) with
  | .sort l => isZeroLevel l
  | _ => return false

/-- Proof irrelevance: two proofs of the same proposition are equal. -/
def isDefEqProofIrrel (m : Methods) (t s : Expr) : TC LBool := do
  let tType ← m.inferType t true
  if !(← isProp m tType) then return .undef
  let sType ← m.inferType s true
  return .ofBool (← m.isDefEq tType sType)

def isDefEqArgs (m : Methods) (t s : Expr) : TC Bool := do
  let as := t.getAppArgs
  let bs := s.getAppArgs
  if as.size != bs.size then return false
  for i in [0:as.size] do
    if !(← m.isDefEq as[i]! bs[i]!) then return false
  return true

/-- Congruence for applications with the same number of arguments. -/
def isDefEqApp (m : Methods) (t s : Expr) : TC Bool := do
  if !t.isApp || !s.isApp then return false
  if t.getAppNumArgs != s.getAppNumArgs then return false
  if !(← m.isDefEq t.getAppFn s.getAppFn) then return false
  isDefEqArgs m t s

inductive DeltaStatus where
  | equal | differ | unknown
  | continue (t s : Expr)

/-- One step of lazy δ: unfold the side whose head definition is higher (both
when equal, after trying argument congruence for the same constant). -/
def lazyDeltaStep (m : Methods) (t s : Expr) : TC DeltaStatus := do
  let unfold (e : Expr) : TC Expr := do
    match ← unfoldDefinition? e with
    | some e' => whnfCore m e'
    | none => return e
  let dt ← isDelta t
  let ds ← isDelta s
  let (t, s) ← match dt, ds with
    | none, none => return .unknown
    | some _, none => pure (← unfold t, s)
    | none, some _ => pure (t, ← unfold s)
    | some ct, some cs =>
      let ht := ct.unfoldHints?.getD .opaque
      let hs := cs.unfoldHints?.getD .opaque
      let c := ht.compare hs
      if c < 0 then pure (← unfold t, s)
      else if c > 0 then pure (t, ← unfold s)
      else do
        if t.isApp && s.isApp && ct.name == cs.name && (ht matches .regular _) then
          if !(← get).failCache.contains (t, s) then
            if (← isDefEqLevels (constLevels t.getAppFn) (constLevels s.getAppFn)) &&
               (← isDefEqArgs m t s) then
              return .equal
            modify fun st => { st with failCache := st.failCache.insert (t, s) }
        pure (← unfold t, ← unfold s)
  match ← quickIsDefEq m t s with
  | .true => return .equal
  | .false => return .differ
  | .undef => return .continue t s

/-- Literals against `Nat.zero` and `Nat.succ` (Lean's `is_def_eq_offset`):
both zero, or both successors with equal predecessors. Nothing is expanded:
`1000000 ≡ Nat.succ 999999` compares `999999` with `999999`. -/
def isDefEqOffset (m : Methods) (t s : Expr) : TC LBool := do
  let env ← env
  if !env.natUnary then return .undef
  if natValue? env t == some 0 && natValue? env s == some 0 then return .true
  match natPred? env t, natPred? env s with
  | some a, some b => return .ofBool (← m.isDefEq a b)
  | _, _ => return .undef

/-- Lazy δ until both sides are stuck (`.undef` with the stuck forms) or the
answer is known. -/
def lazyDeltaReduction (m : Methods) (t s : Expr) : TC (LBool × Expr × Expr) := do
  let mut t := t
  let mut s := s
  for _ in [0:(← limits).maxSteps + 1] do
    tick
    match ← isDefEqOffset m t s with
    | .true => return (.true, t, s)
    | .false => return (.false, t, s)
    | .undef => pure ()
    if let some t' ← reduceNat m t then
      return (.ofBool (← m.isDefEq t' s), t, s)
    if let some s' ← reduceNat m s then
      return (.ofBool (← m.isDefEq t s'), t, s)
    match ← lazyDeltaStep m t s with
    | .equal => return (.true, t, s)
    | .differ => return (.false, t, s)
    | .unknown => return (.undef, t, s)
    | .continue t' s' => t := t'; s := s'
  throw .outOfSteps

/-- η: `fn (x: A): s x ≡ s` when `t` is an abstraction and `s` is not but
has a function type. -/
def tryEtaExpansionCore (m : Methods) (t s : Expr) : TC Bool := do
  if !t.isLambda || s.isLambda then return false
  match ← m.whnf (← m.inferType s true) with
  | .pi n d _ => m.isDefEq t (.lam n d (.app s (.bvar 0)))
  | _ => return false

def tryEtaExpansion (m : Methods) (t s : Expr) : TC Bool := do
  if ← tryEtaExpansionCore m t s then return true
  tryEtaExpansionCore m s t

/-! ### Record η and unit-like types -/

/-- The constructor at the head of `e`, applied to all its parameters and
fields. -/
def ctorApp? (env : Environment) (e : Expr) : Option ConstructorVal :=
  match e.getAppFn with
  | .const n _ =>
    match env.findCtor? n with
    | some cv => if e.getAppNumArgs == cv.numParams + cv.numFields then some cv else none
    | none => none
  | _ => none

/-- The fields of `t : I ps`, for a record-like `I` outside `Prop` with
constructor `cv`, read with the recursor: field `j` is
`I.rec.{M_j, ls} ps (fn (y (I ps)) T_j[f_i := field i of y]) (fn fs f_j) t`,
where `T_j : Sort M_j` is the type of field `j`. Projections are built
without unfolding anything, so they cannot loop. -/
def recordFields (m : Methods) (iv : InductiveVal) (cv : ConstructorVal) (ls : List Level)
    (ps : Array Expr) (t : Expr) : TC (Option (Array Expr)) := do
  if cv.levelParams.length != ls.length then return none
  guardLevels ls
  -- the constructor type after the parameters: `pi fs, I ps`
  let mut tel := cv.type.instantiateLevelParams cv.levelParams ls
  chargeFor tel
  for p in ps do
    match tel with
    | .pi _ _ b => tel ← instantiate1 b p
    | _ => return none
  let telFields := tel
  -- pass 1: field locals, their sorts, and the minor premises `fn fs f_j`
  let mut fls : Array Expr := #[]
  let mut lvls : Array Level := #[]
  for _ in [0:cv.numFields] do
    match tel with
    | .pi n d b =>
      let d ← instantiateRev d fls
      match ← m.whnf (← m.inferType d true) with
      | .sort l => lvls := lvls.push l
      | _ => return none
      fls := fls.push (← mkLocal n d)
      tel := b
    | _ => return none
  let mut minors : Array Expr := #[]
  for j in [0:fls.size] do
    minors := minors.push (← mkBinding false fls fls[j]!)
  -- pass 2: motives, built over a local `y` and the projections of `y`
  let y ← mkLocal "y" (Expr.mkAppN (.const iv.name ls) ps)
  let recName := iv.name ++ ".rec"
  let mut qy : Array Expr := #[]
  let mut res : Array Expr := #[]
  tel := telFields
  for j in [0:cv.numFields] do
    match tel with
    | .pi _ d b =>
      let motive ← mkBinding false #[y] (← instantiateRev d qy)
      let proj (x : Expr) : Expr :=
        Expr.mkAppN (.const recName (lvls[j]! :: ls)) (ps ++ #[motive, minors[j]!, x])
      qy := qy.push (proj y)
      res := res.push (← guardTerm (proj t))
      tel := b
    | _ => return none
  return some res

/-- Record η with `s` a constructor application: `C ps a_1 ... a_k ≡ t` when
`t` has the same record type and each `a_i ≡` field `i` of `t`. Only for
record-like types (one constructor, no indices, no recursive field) outside
`Prop`; in `Prop` proof irrelevance already decides. -/
def tryEtaStructCore (m : Methods) (t s : Expr) : TC Bool := do
  let env ← env
  let some cv := ctorApp? env s | return false
  if (ctorApp? env t).isSome then return false  -- congruence already decided
  let some iv := env.findInduct? cv.induct | return false
  if !iv.isRecordLike || iv.inProp then return false
  if !(← m.isDefEq (← m.inferType t true) (← m.inferType s true)) then return false
  let args := s.getAppArgs
  let ls := constLevels s.getAppFn
  let some fs ← recordFields m iv cv ls (args.extract 0 cv.numParams) t | return false
  for i in [0:cv.numFields] do
    if !(← m.isDefEq fs[i]! args[cv.numParams + i]!) then return false
  return true

def tryEtaStruct (m : Methods) (t s : Expr) : TC Bool := do
  if ← tryEtaStructCore m t s then return true
  tryEtaStructCore m s t

/-- Any two terms of the same record-like type whose constructor has no
fields are equal. -/
def isDefEqUnitLike (m : Methods) (t s : Expr) : TC Bool := do
  let tType ← m.whnf (← m.inferType t true)
  let .const I _ := tType.getAppFn | return false
  let env ← env
  let some iv := env.findInduct? I | return false
  if !iv.isRecordLike then return false
  let [c] := iv.ctors | return false
  let some cv := env.findCtor? c | return false
  if cv.numFields != 0 then return false
  m.isDefEq tType (← m.inferType s true)

/-- `t ≡ s` for two well-typed terms. Recursive calls go through `m`. -/
def isDefEqCore (m : Methods) (t s : Expr) : TC Bool := do
  tick
  match ← quickIsDefEq m t s with
  | .true => return true
  | .false => return false
  | .undef => pure ()
  let tn ← whnfCore m t
  let sn ← whnfCore m s
  match ← quickIsDefEq m tn sn with
  | .true => return true
  | .false => return false
  | .undef => pure ()
  match ← isDefEqProofIrrel m tn sn with
  | .true => return true
  | .false => return false
  | .undef => pure ()
  let (r, tn, sn) ← lazyDeltaReduction m tn sn
  match r with
  | .true => return true
  | .false => return false
  | .undef => pure ()
  match tn, sn with
  | .const a ls, .const b ks =>
    if a == b && (← isDefEqLevels ls ks) then return true
  | .fvar a, .fvar b => if a == b then return true
  | _, _ => pure ()
  if ← isDefEqApp m tn sn then return true
  if ← tryEtaExpansion m tn sn then return true
  if ← tryEtaStruct m tn sn then return true
  if ← isDefEqUnitLike m tn sn then return true
  return false

/-- The `isDefEq` of one recursion depth: run the algorithm and remember
equalities that hold. -/
def isDefEqImpl (m : Methods) (t s : Expr) : TC Bool := do
  let r ← isDefEqCore m t s
  if r then modify fun st => { st with eqvCache := st.eqvCache.insert (t, s) }
  return r

end Pirx.Kernel
