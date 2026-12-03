/-
Inductive declarations and quotients (docs/kernel.md sections 5 and 6,
docs/kernel-format.md "Round 2 contract"), and `addDecl`, the one way to
extend the environment. Follows Lean 4's `inductive.cpp` and `quot.cpp` for a
single inductive family (no mutual or nested types). Part of the trusted
kernel.

An inductive declaration is checked in stages, each on an environment that
holds exactly what it may use:

1. on `env`: the type is a type and ends in a sort after its parameters and
   indices (weak head normal form at each step); its universe `L` is `0` for
   every value of the level parameters, or for none;
2. on `env` plus the type (with no constructors): each constructor type is
   well typed, starts with the parameters, has fields in universes `≤ L`
   (unless `L` is `0`), strictly positive fields, and ends in the type
   applied to exactly the parameters and to index terms that do not mention
   it. The recursor and its ι rules are generated here;
3. the generated recursor type and ι rules are type checked again on the
   final environment, so a mistake in the generation is an error, not an
   unsound constant.

Strict positivity reduces each field type to weak head normal form, with δ, at
each `pi` (as Lean does): an occurrence hidden behind a definition is found
once the definition unfolds, and an occurrence that reduction removes is no
occurrence. Domains and index terms are checked syntactically, which can only
refuse more.
-/
import Pirx.Kernel.Infer

namespace Pirx.Kernel

open TC

/-- The constant `n` occurs in `e` (with any level arguments). -/
def occursConst (n : Name) : Expr → Bool
  | .const c _ => c == n
  | .app f a => occursConst n f || occursConst n a
  | .lam _ t b | .pi _ t b => occursConst n t || occursConst n b
  | .letE _ t v b => occursConst n t || occursConst n v || occursConst n b
  | _ => false

/-- The name of the recursor of `n`. -/
def recName (n : Name) : Name := n ++ ".rec"

/-- What a checked inductive type looks like to the constructor checks. -/
structure IndHeader where
  name : Name
  levels : List Level
  numParams : Nat
  numIndices : Nat
  level : Level
  inProp : Bool

/-- `t` is `I.{levels} ps ks` with exactly the parameters `ps` and one index
term per index, none of which mentions `I`; returns the index terms. -/
def validIndApp (h : IndHeader) (ps : Array Expr) (t : Expr) : Option (Array Expr) :=
  match t.getAppFn with
  | .const n ls =>
    if n != h.name || !(ls == h.levels) then none else
    let args := t.getAppArgs
    if args.size != h.numParams + h.numIndices then none
    else if !((List.range ps.size).all fun i => args[i]! == ps[i]!) then none
    else
      let ks := args.extract h.numParams args.size
      if ks.any (occursConst h.name) then none else some ks
  | _ => none

/-- The parameters, indices and sort of an inductive type, as local
variables; each step is reduced to weak head normal form. -/
def typeTelescope (m : Methods) (name : Name) (type : Expr) (numParams : Nat) :
    TC (Array Expr × Array Expr × Level) := do
  let mut t := type
  let mut ps : Array Expr := #[]
  let mut is : Array Expr := #[]
  for _ in [0:(← limits).maxSteps + 1] do
    tick
    match ← m.whnf t with
    | .pi n d b =>
      let x ← mkLocal n d
      if ps.size < numParams then ps := ps.push x else is := is.push x
      t ← instantiate1 b x
    | .sort l =>
      if ps.size < numParams then
        throw (.other s!"inductive `{name}`: its type has fewer than {numParams} parameters")
      return (ps, is, l)
    | _ => throw (.other s!"inductive `{name}`: its type does not end in a sort")
  throw .outOfSteps

/-- Strict positivity of a field type (Lean's `check_positivity`). `none` for
a field that does not mention the type, `some (ys, ks)` for a recursive field
`(pi ys (I ps ks))`; anything else is an error. -/
def checkPositivity (m : Methods) (h : IndHeader) (ps : Array Expr) (what : String) :
    Nat → Expr → TC (Option (Array Expr × Array Expr))
  | 0, _ => throw .termTooDeep
  | fuel + 1, t => do
    tick
    let t ← m.whnf t
    if !occursConst h.name t then return none
    match t with
    | .pi n d b =>
      if occursConst h.name d then
        throw (.other s!"{what} has a non-positive occurrence of `{h.name}` (on the left of an arrow)")
      let y ← mkLocal n d
      match ← checkPositivity m h ps what fuel (← instantiate1 b y) with
      | some (ys, ks) => return some (#[y] ++ ys, ks)
      | none => return none
    | _ =>
      match validIndApp h ps t with
      | some ks => return some (#[], ks)
      | none => throw (.other s!"{what} has an occurrence of `{h.name}` that is not strictly positive (nested in another term, or not applied to exactly the parameters)")

structure FieldInfo where
  fvar : Expr
  level : Level
  /-- For a recursive field `(pi ys (I ps ks))`: `ys` and `ks`. -/
  rec? : Option (Array Expr × Array Expr)
  deriving Inhabited

structure CtorInfo where
  name : Name
  type : Expr
  fields : Array FieldInfo
  /-- The index terms of the constructor's result. -/
  indices : Array Expr
  deriving Inhabited

/-- Check one constructor type against the inductive type with parameters
`ps` (checks 3 to 6 of the contract). -/
def checkCtor (m : Methods) (h : IndHeader) (ps : Array Expr) (cname : Name) (ctype : Expr) :
    TC CtorInfo := do
  let err {α : Type} (msg : String) : TC α := throw (.other s!"constructor `{cname}`: {msg}")
  let _ ← ensureSort m (← m.inferType ctype false) ctype
  let mut t := ctype
  for i in [0:ps.size] do
    match t with
    | .pi _ d b =>
      let pType := (← getLocal (fvarId! ps[i]!)).type
      if !(← m.isDefEq d pType) then
        err s!"parameter {i + 1} does not match the parameters of `{h.name}`"
      t ← instantiate1 b ps[i]!
    | _ => err s!"its type does not start with the {ps.size} parameters of `{h.name}`"
  let mut fields : Array FieldInfo := #[]
  for _ in [0:ctype.depth + 1] do
    match t with
    | .pi n d b =>
      let k := fields.size + 1
      let l ← ensureSort m (← m.inferType d false) d
      if !h.inProp && !(← isLevelLeq l h.level) then
        err s!"field {k} lives in a universe that is not ≤ the universe of `{h.name}`"
      let r ← checkPositivity m h ps s!"field {k} of constructor `{cname}`"
        ((← limits).maxDepth + 1) d
      let f ← mkLocal n d
      fields := fields.push { fvar := f, level := l, rec? := r }
      t ← instantiate1 b f
    | _ => break
  match validIndApp h ps t with
  | some js => return { name := cname, type := ctype, fields, indices := js }
  | none =>
    err s!"its result must be `{h.name}` applied to exactly its parameters, in order, and to {h.numIndices} index term(s) that do not mention `{h.name}`"

/-- A level parameter name not among `lps`. -/
def freshLevelName (lps : List Name) : Name := Id.run do
  let mut n := "u"
  for i in [0:lps.length + 1] do
    if !lps.contains n then return n
    n := s!"u_{i + 1}"
  return n

/-- Everything generated for an inductive declaration. -/
structure IndResult where
  induct : InductiveVal
  ctors : Array ConstructorVal
  recursor : RecursorVal
  /-- The type each ι rule's right-hand side must have. -/
  ruleTypes : Array Expr

/-- Stage 2: the constructors, then the recursor and its ι rules. -/
def checkCtorsAndBuildRec (m : Methods) (d : InductiveDecl) (inProp : Bool) : TC IndResult := do
  let lvls := d.levelParams.map Level.param
  let (ps, is, level) ← typeTelescope m d.name d.type d.numParams
  let h : IndHeader := { name := d.name, levels := lvls, numParams := d.numParams,
                         numIndices := is.size, level, inProp }
  let mut ctors : Array CtorInfo := #[]
  for (cname, ctype) in d.ctors do
    ctors := ctors.push (← checkCtor m h ps cname ctype)
  -- elimination into every universe, or only into `Prop`
  let mut largeElim := !inProp || ctors.size == 0
  if inProp && ctors.size == 1 then
    largeElim := true
    let c := ctors[0]!
    for f in c.fields do
      if !(← isZeroLevel f.level) && !c.indices.any (· == f.fvar) then
        largeElim := false
  let elimName := freshLevelName d.levelParams
  let recLps := if largeElim then elimName :: d.levelParams else d.levelParams
  let elimLevel : Level := if largeElim then .param elimName else .zero
  -- motive, minor premises, recursor type
  let indConst := Expr.const d.name lvls
  let major ← mkLocal "t" (Expr.mkAppN indConst (ps ++ is))
  let motive ← mkLocal "motive" (← mkBinding true (is.push major) (.sort elimLevel))
  let mut minors : Array Expr := #[]
  for c in ctors do
    let mut ihs : Array Expr := #[]
    for f in c.fields do
      if let some (ys, ks) := f.rec? then
        let ihType ← mkBinding true ys (Expr.mkAppN motive (ks.push (Expr.mkAppN f.fvar ys)))
        ihs := ihs.push (← mkLocal "ih" ihType)
    let fs := c.fields.map (·.fvar)
    let concl := Expr.mkAppN motive (c.indices.push (Expr.mkAppN (.const c.name lvls) (ps ++ fs)))
    minors := minors.push (← mkLocal "minor" (← mkBinding true (fs ++ ihs) concl))
  let pmm := ps ++ #[motive] ++ minors
  let recType ← mkBinding true (pmm ++ is ++ #[major]) (Expr.mkAppN motive (is.push major))
  -- ι rules: `fn ps motive minors fs => minor fs ihs`
  let recConst := Expr.const (recName d.name) (recLps.map Level.param)
  let mut rules : Array RecursorRule := #[]
  let mut ruleTypes : Array Expr := #[]
  for i in [0:ctors.size] do
    let c := ctors[i]!
    let fs := c.fields.map (·.fvar)
    let mut ihVals : Array Expr := #[]
    for f in c.fields do
      if let some (ys, ks) := f.rec? then
        let call := Expr.mkAppN recConst (pmm ++ ks ++ #[Expr.mkAppN f.fvar ys])
        ihVals := ihVals.push (← mkBinding false ys call)
    let rhs ← mkBinding false (pmm ++ fs) (Expr.mkAppN minors[i]! (fs ++ ihVals))
    let concl := Expr.mkAppN motive (c.indices.push (Expr.mkAppN (.const c.name lvls) (ps ++ fs)))
    rules := rules.push { ctor := c.name, numFields := fs.size, rhs }
    ruleTypes := ruleTypes.push (← mkBinding true (pmm ++ fs) concl)
  let isRec := ctors.any fun c => c.fields.any (·.rec?.isSome)
  let k := inProp && ctors.size == 1 && ctors[0]!.fields.size == 0
  let induct : InductiveVal :=
    { name := d.name, levelParams := d.levelParams, type := d.type, numParams := d.numParams,
      numIndices := is.size, ctors := d.ctors.map (·.1), isRec, inProp }
  let ctorVals := (ctors.zip (Array.range ctors.size)).map fun (c, i) =>
    { name := c.name, levelParams := d.levelParams, type := c.type, induct := d.name, cidx := i,
      numParams := d.numParams, numFields := c.fields.size : ConstructorVal }
  let recursor : RecursorVal :=
    { name := recName d.name, levelParams := recLps, type := recType, induct := d.name,
      numParams := d.numParams, numIndices := is.size, numMinors := ctors.size,
      rules := rules.toList, k }
  return { induct, ctors := ctorVals, recursor, ruleTypes }

/-- `Nat` with exactly `Nat.zero : Nat` and `Nat.succ : Nat -> Nat`. -/
def isNatShape (v : InductiveVal) (ctors : Array ConstructorVal) : Bool :=
  let nat := Expr.const "Nat" []
  v.name == "Nat" && v.levelParams.isEmpty && v.numParams == 0 && v.numIndices == 0 &&
  match ctors.toList with
  | [z, s] => z.name == "Nat.zero" && z.type == nat &&
      s.name == "Nat.succ" && s.type == .pi "_" nat nat
  | _ => false

/-- `Bool` with exactly `Bool.false : Bool` and `Bool.true : Bool`. -/
def isBoolShape (v : InductiveVal) (ctors : Array ConstructorVal) : Bool :=
  let bool := Expr.const "Bool" []
  v.name == "Bool" && v.levelParams.isEmpty && v.numParams == 0 && v.numIndices == 0 &&
  match ctors.toList with
  | [f, t] => f.name == "Bool.false" && f.type == bool && t.name == "Bool.true" && t.type == bool
  | _ => false

/-- Check an inductive declaration and add the type, its constructors and its
recursor. -/
def addInductive (env : Environment) (d : InductiveDecl) (limits : Limits := {}) :
    Except KernelException Environment := do
  let err {α : Type} (msg : String) : Except KernelException α :=
    liftKernel (throw (.other s!"inductive `{d.name}`: {msg}"))
  -- check 2: new and distinct names
  let names := d.name :: recName d.name :: d.ctors.map (·.1)
  for n in names do
    checkNewName env n d.levelParams
    if (names.filter (· == n)).length > 1 then err s!"the name `{n}` is used twice"
  checkInput limits d.name d.type d.levelParams
  for (c, t) in d.ctors do
    checkInput limits c t d.levelParams
  -- stage 1: the type (check 1) and its universe
  let (numIndices, inProp) ← TC.run env d.levelParams (limits := limits) fun m => do
    let _ ← ensureSort m (← m.inferType d.type false) d.type
    let (_, is, l) ← typeTelescope m d.name d.type d.numParams
    if ← isZeroLevel l then return (is.size, true)
    if ← isLevelLeq (.succ .zero) l then return (is.size, false)
    throw (.other s!"inductive `{d.name}`: its universe is `Prop` for some values of the level parameters and not for others")
  -- stage 2: with the type declared but no constructor yet
  let header : InductiveVal :=
    { name := d.name, levelParams := d.levelParams, type := d.type, numParams := d.numParams,
      numIndices, ctors := [], isRec := false, inProp }
  let env1 := env.insert (.inductInfo header)
  let r ← TC.run env1 d.levelParams (limits := limits) fun m => checkCtorsAndBuildRec m d inProp
  -- stage 3: the generated recursor and ι rules are well typed
  let env2 := r.ctors.foldl (fun e c => e.insert (.ctorInfo c)) (env.insert (.inductInfo r.induct))
  let rv := r.recursor
  TC.run env2 rv.levelParams (limits := limits) fun m => do
    let _ ← ensureSort m (← m.inferType rv.type false) rv.type
  let env3 := env2.insert (.recInfo rv)
  TC.run env3 rv.levelParams (limits := limits) fun m => do
    for (rule, ty) in rv.rules.zip r.ruleTypes.toList do
      let t ← m.inferType rule.rhs false
      if !(← m.isDefEq t ty) then
        throw (.other s!"inductive `{d.name}`: internal error: ι rule of `{rule.ctor}` is ill typed")
  let mut env := env3
  if isNatShape r.induct r.ctors then env := env.setNatUnary
  if isBoolShape r.induct r.ctors then env := env.setBoolCtors
  return env

/-! ### Quotients -/

/-- `Eq` has exactly the shape `(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))`. -/
def checkEqShape (env : Environment) : Except String Unit := do
  let some v := env.findInduct? "Eq" | throw "`(quot)` needs `Eq` to be an inductive type"
  let [u] := v.levelParams | throw "`Eq` must have exactly one level parameter"
  let u := Level.param u
  let eqType := Expr.pi "A" (.sort u) (.pi "a" (.bvar 0) (.pi "_" (.bvar 1) (.sort .zero)))
  let reflType := Expr.pi "A" (.sort u) (.pi "a" (.bvar 0)
    (Expr.mkAppN (.const "Eq" [u]) #[.bvar 1, .bvar 0, .bvar 0]))
  if v.numParams != 2 || v.numIndices != 1 || !(v.type == eqType) then
    throw "`Eq` must have type `(pi (A (sort u)) (pi (a A) (-> A Prop)))` with two parameters"
  if v.ctors != ["Eq.refl"] then throw "`Eq` must have exactly the constructor `Eq.refl`"
  let some c := env.findCtor? "Eq.refl" | throw "`Eq.refl` is missing"
  if !(c.type == reflType) then
    throw "`Eq.refl` must have type `(pi (A (sort u)) (pi (a A) ((@ Eq u) A a a)))`"

/-- `(quot)`: add `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`. -/
def addQuot (env : Environment) (limits : Limits := {}) : Except KernelException Environment := do
  if let .error msg := checkEqShape env then liftKernel (throw (.other msg))
  let names := ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
  for n in names do checkNewName env n []
  let types ← TC.run env ["u", "v"] (limits := limits) fun _ => do
    let u := Level.param "u"
    let v := Level.param "v"
    let arrow (a b : Expr) : Expr := .pi "_" a b
    let prop := Expr.sort .zero
    let A ← mkLocal "A" (.sort u)
    let r ← mkLocal "r" (arrow A (arrow A prop))
    let quotAr := Expr.mkAppN (.const "Quot" [u]) #[A, r]
    let quotType ← mkBinding true #[A, r] (.sort u)
    let a ← mkLocal "a" A
    let mkType ← mkBinding true #[A, r, a] quotAr
    let B ← mkLocal "B" (.sort v)
    let f ← mkLocal "f" (arrow A B)
    let b ← mkLocal "b" A
    let eqfab := Expr.mkAppN (.const "Eq" [v]) #[B, .app f a, .app f b]
    let h ← mkLocal "h" (← mkBinding true #[a, b] (arrow (Expr.mkAppN r #[a, b]) eqfab))
    let q ← mkLocal "q" quotAr
    let liftType ← mkBinding true #[A, r, B, f, h, q] B
    let P ← mkLocal "B" (arrow quotAr prop)
    let mkA := Expr.mkAppN (.const "Quot.mk" [u]) #[A, r, a]
    let hInd ← mkLocal "mk" (← mkBinding true #[a] (.app P mkA))
    let indType ← mkBinding true #[A, r, P, hInd, q] (.app P q)
    return [("Quot", ["u"], quotType, QuotKind.type), ("Quot.mk", ["u"], mkType, .ctor),
            ("Quot.lift", ["u", "v"], liftType, .lift), ("Quot.ind", ["u"], indType, .ind)]
  let mut env := env
  for (name, lps, type, kind) in types do
    TC.run env lps (limits := limits) fun m => do
      let _ ← ensureSort m (← m.inferType type false) type
    env := env.insert (.quotInfo { name, levelParams := lps, type, kind })
  return env

/-! ### Declarations -/

/-- After `n` is added: when it is one of the literal operations, has no
level parameters, is not a constructor or recursor, and its type is `≡` to
`(-> Nat (-> Nat Nat))` (or `Bool` for `Nat.beq` and `Nat.ble`, with `Bool`
of the right shape), its applications to literals compute from now on. -/
def registerNatOp (env : Environment) (n : Name) (limits : Limits) : Environment := Id.run do
  let some op := NatOp.ofName? n | return env
  let some c := env.find? n | return env
  if !c.levelParams.isEmpty then return env
  match c with
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => pure ()
  | _ => return env
  let natOk := match env.find? "Nat" with
    | some (.axiomInfo v) => v.levelParams.isEmpty
    | some (.opaqueInfo v) => v.levelParams.isEmpty
    | some (.inductInfo _) => env.natUnary
    | _ => false
  if !natOk then return env
  if op.isPred && !env.boolCtors then return env
  let nat := Expr.const "Nat" []
  let res := if op.isPred then Expr.const "Bool" [] else nat
  let expected := Expr.pi "_" nat (.pi "_" nat res)
  let ok := TC.run env [] (limits := limits) fun m => do
    let _ ← ensureSort m (← m.inferType expected false) expected
    m.isDefEq c.type expected
  match ok with
  | .ok true => return env.addNatOp n op
  | _ => return env

/-- Check a declaration and add it to the environment. -/
def addDecl (env : Environment) (d : Declaration) (limits : Limits := {}) :
    Except KernelException Environment := do
  match d with
  | .inductDecl v => addInductive env v limits
  | .quotDecl => addQuot env limits
  | .axiomDecl v => return registerNatOp (← addConstantDecl env v.toConstantVal d limits) v.name limits
  | .defnDecl v => return registerNatOp (← addConstantDecl env v.toConstantVal d limits) v.name limits
  | .thmDecl v => return registerNatOp (← addConstantDecl env v.toConstantVal d limits) v.name limits
  | .opaqueDecl v => return registerNatOp (← addConstantDecl env v.toConstantVal d limits) v.name limits

end Pirx.Kernel
