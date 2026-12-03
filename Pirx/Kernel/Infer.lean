/-
Type inference (docs/kernel.md section 3), declaration checking and the entry
points of the kernel. Follows Lean 4's `type_checker::infer_type_core`: with
`inferOnly = false` every rule's premises are checked; with `inferOnly = true`
the term is trusted (it is a subterm or reduct of a checked term) and only its
type is computed. Part of the trusted kernel.
-/
import Pirx.Kernel.DefEq

namespace Pirx.Kernel

open TC

/-- `t` reduced to a `Sort`; `e` is the term whose type `t` is (for errors). -/
def ensureSort (m : Methods) (t e : Expr) : TC Level := do
  if let .sort l := t then return l
  match ← m.whnf t with
  | .sort l => return l
  | _ => throw (.typeExpected e t)

/-- `t` reduced to a function type; `f` is the term whose type `t` is. -/
def ensurePi (m : Methods) (t f : Expr) : TC Expr := do
  if t.isPi then return t
  let t' ← m.whnf t
  if t'.isPi then return t'
  throw (.funExpected f t)

/-- The type of a literal: the constant `Nat` or `String` of the environment,
which must take no level arguments. It must be an axiom or an opaque constant
(an abstract type), or, for `Nat`, the inductive type of `Nat.zero` and
`Nat.succ`: a definition or another inductive type could be empty (`False`),
and a literal would then prove anything. -/
def literalType (n : Name) : TC Expr := do
  let env ← env
  match env.find? n with
  | some c =>
    if !c.levelParams.isEmpty then throw (.literalType n)
    let ok := match c with
      | .axiomInfo _ | .opaqueInfo _ => true
      | .inductInfo _ => n == "Nat" && env.natUnary
      | _ => false
    if ok then return .const n [] else throw (.literalType n)
  | none => throw (.literalType n)

def inferConst (n : Name) (ls : List Level) (inferOnly : Bool) : TC Expr := do
  let c ← getConst n
  if c.levelParams.length != ls.length then
    throw (.levelArgCount n c.levelParams.length ls.length)
  if !inferOnly then
    for l in ls do checkLevel l
  guardLevels ls
  let t := c.type.instantiateLevelParams c.levelParams ls
  chargeFor t
  return t

/-- Applications, a whole spine at a time. -/
def inferApp (m : Methods) (e : Expr) (inferOnly : Bool) : TC Expr := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let mut fType ← m.inferType f inferOnly
  if !inferOnly then
    let mut fn := f
    for a in args do
      match ← ensurePi m fType fn with
      | .pi _ d b =>
        let aType ← m.inferType a false
        if !(← m.isDefEq aType d) then
          throw (.appTypeMismatch (.app fn a) d aType)
        fType ← instantiate1 b a
      | _ => throw (.funExpected fn fType)
      fn := .app fn a
    return fType
  else
    -- Lean's `infer_app` in infer-only mode: substitute lazily
    let mut j := 0
    for i in [0:args.size] do
      match fType with
      | .pi _ _ b => fType := b
      | _ =>
        let t ← instantiateRev fType (args.extract j i)
        match ← ensurePi m t (e.getAppFn.mkAppRange 0 i args) with
        | .pi _ _ b => fType := b
        | _ => throw (.funExpected f t)
        j := i
    instantiateRev fType (args.extract j args.size)

def inferLambda (m : Methods) (e : Expr) (inferOnly : Bool) : TC Expr := do
  let mut fvars : Array Expr := #[]
  let mut e := e
  for _ in [0:e.depth] do
    match e with
    | .lam n d b =>
      let d ← instantiateRev d fvars
      if !inferOnly then
        let _ ← ensureSort m (← m.inferType d false) d
      fvars := fvars.push (← mkLocal n d)
      e := b
    | _ => break
  let r ← m.inferType (← instantiateRev e fvars) inferOnly
  mkBinding true fvars r

def inferPi (m : Methods) (e : Expr) (inferOnly : Bool) : TC Expr := do
  let mut fvars : Array Expr := #[]
  let mut us : Array Level := #[]
  let mut e := e
  for _ in [0:e.depth] do
    match e with
    | .pi n d b =>
      let d ← instantiateRev d fvars
      us := us.push (← ensureSort m (← m.inferType d inferOnly) d)
      fvars := fvars.push (← mkLocal n d)
      e := b
    | _ => break
  let body ← instantiateRev e fvars
  let mut r ← ensureSort m (← m.inferType body inferOnly) body
  for k in [0:us.size] do
    r := .imax us[us.size - 1 - k]! r
  return .sort r

/-- Local definitions: the body is checked with `x := v` in the context, so it
may rely on the value; the type keeps the `let`s it mentions, which is
`B[x := v]` up to ζ. -/
def inferLet (m : Methods) (e : Expr) (inferOnly : Bool) : TC Expr := do
  let mut fvars : Array Expr := #[]
  let mut e := e
  for _ in [0:e.depth] do
    match e with
    | .letE n t v b =>
      let t ← instantiateRev t fvars
      let v ← instantiateRev v fvars
      if !inferOnly then
        let _ ← ensureSort m (← m.inferType t false) t
        let vType ← m.inferType v false
        if !(← m.isDefEq vType t) then throw (.letTypeMismatch n t vType)
      fvars := fvars.push (← mkLocal n t v)
      e := b
    | _ => break
  let r ← m.inferType (← instantiateRev e fvars) inferOnly
  -- keep only the `let`s the type depends on, directly or through later ones
  let mut used : Array Bool := Array.replicate fvars.size false
  for k in [0:fvars.size] do
    let i := fvars.size - 1 - k
    let id := fvarId! fvars[i]!
    let mut u := r.hasFVarId id
    if !u then
      for j in [i+1:fvars.size] do
        if used[j]! then
          let d ← getLocal (fvarId! fvars[j]!)
          if d.type.hasFVarId id || (d.value?.map (·.hasFVarId id)).getD false then
            u := true
            break
    used := used.set! i u
  mkBinding true ((fvars.zip used).filterMap fun (x, u) => if u then some x else none) r

/-- `inferType` of one recursion depth. -/
def inferTypeImpl (m : Methods) (e : Expr) (inferOnly : Bool) : TC Expr := do
  tick
  let st ← get
  let cached := if inferOnly then st.inferOnlyCache[e]? else st.inferCache[e]?
  if let some t := cached then return t
  let t ← match e with
    | .bvar _ => throw .looseBVar
    | .fvar id => pure (← getLocal id).type
    | .sort l => do
      if !inferOnly then checkLevel l
      pure (.sort (.succ l))
    | .const n ls => inferConst n ls inferOnly
    | .app .. => inferApp m e inferOnly
    | .lam .. => inferLambda m e inferOnly
    | .pi .. => inferPi m e inferOnly
    | .letE .. => inferLet m e inferOnly
    | .natLit _ => literalType "Nat"
    | .strLit _ => literalType "String"
  let t ← guardTerm t
  modify fun s =>
    if inferOnly then { s with inferOnlyCache := s.inferOnlyCache.insert e t }
    else { s with inferCache := s.inferCache.insert e t }
  return t

/-! ### Tying the knot -/

/-- The operations of depth `d + 1`, given those of depth `d`. -/
def Methods.step (m : Methods) : Methods where
  whnf := whnfImpl m
  inferType := inferTypeImpl m
  isDefEq := isDefEqImpl m

/-- Operations that may nest `depth` times; the innermost record fails with
`recursionTooDeep`. Built by a loop, so building it needs no recursion. -/
def Methods.ofDepth (depth : Nat) : Methods := Id.run do
  let mut m : Methods := default
  for _ in [0:depth] do
    m := m.step
  return m

/-- The operations for the default limits, built once. -/
def defaultMethods : Methods := Methods.ofDepth ({} : Limits).maxRecDepth

/-- Run a checker computation on closed terms with the given level
parameters in scope. -/
def TC.run {α : Type} (env : Environment) (levelParams : List Name) (x : Methods → TC α)
    (limits : Limits := {}) : Except KernelException α :=
  let m := if limits.maxRecDepth == ({} : Limits).maxRecDepth then defaultMethods
    else Methods.ofDepth limits.maxRecDepth
  let (r, st) := StateT.run (ExceptT.run (ReaderT.run (x m) { env, levelParams, limits })) {} |>.run
  match r with
  | .ok a => Except.ok a
  | .error e => Except.error { err := e, lctx := st.lctx }

/-- Terms handed to the kernel from outside must respect the size limits too. -/
def guardInput (limits : Limits) (e : Expr) : Except KernelError Unit := do
  if e.depth > limits.maxDepth then throw .termTooDeep
  if e.size > limits.maxSize then throw .termTooLarge

/-! ### Declarations -/

/-- A term given to the kernel must be closed and use only the given level
parameters. -/
def checkClosed (name : Name) (e : Expr) (levelParams : List Name) : Except KernelError Unit := do
  if e.hasLooseBVars || e.hasFVar then throw (.declHasFreeVars name)
  match e.findLevel? (fun l => !l.params.all levelParams.contains) with
  | some l => throw (.undefinedLevelParam ((l.params.find? (!levelParams.contains ·)).getD "?"))
  | none => pure ()

/-- Height of a definition: one more than the highest definition its value
mentions, as in Lean. -/
def definitionHeight (env : Environment) (value : Expr) : Nat :=
  value.foldConsts (fun h n =>
    match env.find? n with
    | some (.defnInfo v) => Nat.max h v.hints.height
    | _ => h) 0 + 1

/-- Run a check on its own (an error keeps no local context). -/
def liftKernel {α : Type} (x : Except KernelError α) : Except KernelException α :=
  x.mapError fun e => { err := e }

/-- The name is new and the level parameters are distinct. -/
def checkNewName (env : Environment) (name : Name) (levelParams : List Name) :
    Except KernelException Unit := do
  if env.contains name then liftKernel (throw (.alreadyDeclared name))
  match levelParams.findSome? (fun p =>
      if (levelParams.filter (· == p)).length > 1 then some p else none) with
  | some p => liftKernel (throw (.duplicateLevelParam p))
  | none => pure ()

/-- A term handed to the kernel: within the size limits, closed, and using
only the given level parameters. -/
def checkInput (limits : Limits) (name : Name) (e : Expr) (levelParams : List Name) :
    Except KernelException Unit := liftKernel do
  guardInput limits e
  checkClosed name e levelParams

/-- Check an axiom, definition, theorem or opaque constant and add it to the
environment (`Inductive.lean` handles the other declarations). -/
def addConstantDecl (env : Environment) (cv : ConstantVal) (d : Declaration) (limits : Limits := {}) :
    Except KernelException Environment := do
  checkNewName env cv.name cv.levelParams
  checkInput limits cv.name cv.type cv.levelParams
  let checkType : Methods → TC Level := fun m => do
    ensureSort m (← m.inferType cv.type false) cv.type
  let checkValue (value : Expr) : Except KernelException Unit := do
    checkInput limits cv.name value cv.levelParams
    TC.run env cv.levelParams (limits := limits) fun m => do
      let _ ← checkType m
      let vType ← m.inferType value false
      if !(← m.isDefEq vType cv.type) then throw (.declTypeMismatch cv.name cv.type vType)
  match d with
  | .axiomDecl v =>
    let _ ← TC.run env cv.levelParams checkType (limits := limits)
    return env.insert (.axiomInfo v)
  | .defnDecl v =>
    checkValue v.value
    return env.insert (.defnInfo { v with hints := .regular (definitionHeight env v.value) })
  | .thmDecl v =>
    TC.run env cv.levelParams (limits := limits) fun m => do
      let l ← checkType m
      if !(← isZeroLevel l) then throw (.theoremNotProp cv.name cv.type)
    checkValue v.value
    return env.insert (.thmInfo v)
  | .opaqueDecl v =>
    checkValue v.value
    return env.insert (.opaqueInfo v)
  | _ => liftKernel (throw (.other "internal error: not a constant declaration"))

/-! ### Entry points for closed terms -/

/-- The type of a closed term, fully checked. -/
def inferClosed (env : Environment) (levelParams : List Name) (e : Expr) (limits : Limits := {}) :
    Except KernelException Expr :=
  TC.run env levelParams (limits := limits) fun m => do
    let _ ← guardTerm e
    m.inferType e false

/-- `e : type` for closed terms: both are well typed, `type` is a type, and
the inferred type of `e` is `≡` to `type`. -/
def checkHasType (env : Environment) (levelParams : List Name) (e type : Expr) (limits : Limits := {}) :
    Except KernelException Bool :=
  TC.run env levelParams (limits := limits) fun m => do
    let _ ← guardTerm e
    let _ ← guardTerm type
    let _ ← ensureSort m (← m.inferType type false) type
    let t ← m.inferType e false
    m.isDefEq t type

/-- `a ≡ b` for two closed terms that are first checked to be well typed. -/
def isDefEqClosed (env : Environment) (levelParams : List Name) (a b : Expr) (limits : Limits := {}) :
    Except KernelException Bool :=
  TC.run env levelParams (limits := limits) fun m => do
    let _ ← guardTerm a
    let _ ← guardTerm b
    let _ ← m.inferType a false
    let _ ← m.inferType b false
    m.isDefEq a b

/-- The normal form of a closed term that is first checked to be well typed. -/
def normalizeClosed (env : Environment) (levelParams : List Name) (e : Expr) (limits : Limits := {}) :
    Except KernelException Expr :=
  TC.run env levelParams (limits := limits) fun m => do
    let _ ← guardTerm e
    let _ ← m.inferType e false
    normalize m (limits.maxDepth + 1) e

/-- The normal form of the type of a closed term, which is first checked to be
well typed. -/
def normalizeTypeClosed (env : Environment) (levelParams : List Name) (e : Expr) (limits : Limits := {}) :
    Except KernelException Expr :=
  TC.run env levelParams (limits := limits) fun m => do
    let _ ← guardTerm e
    let t ← m.inferType e false
    normalize m (limits.maxDepth + 1) t

end Pirx.Kernel
