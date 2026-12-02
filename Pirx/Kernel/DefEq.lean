/-
Definitional equality (docs/kernel.md section 4), following Lean 4's
`type_checker::is_def_eq_core`: a quick structural check, weak head normal
forms without δ, proof irrelevance, lazy δ (the definition with the greater
height unfolds first), then congruence and η. Results that hold are cached.
Part of the trusted kernel.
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

/-- Lazy δ until both sides are stuck (`.undef` with the stuck forms) or the
answer is known. -/
def lazyDeltaReduction (m : Methods) (t s : Expr) : TC (LBool × Expr × Expr) := do
  let mut t := t
  let mut s := s
  for _ in [0:(← limits).maxSteps + 1] do
    tick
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
  -- round 2: record η, unit-like types, string literal expansion
  return false

/-- The `isDefEq` of one recursion depth: run the algorithm and remember
equalities that hold. -/
def isDefEqImpl (m : Methods) (t s : Expr) : TC Bool := do
  let r ← isDefEqCore m t s
  if r then modify fun st => { st with eqvCache := st.eqvCache.insert (t, s) }
  return r

end Pirx.Kernel
