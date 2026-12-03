/-
Declarations, the environment of checked constants, and kernel errors
(docs/kernel.md section 2). Part of the trusted kernel.

Shaped after Lean 4: a `Declaration` is what is submitted for checking, a
`ConstantInfo` is what the environment stores. Inductive types (`inductDecl`,
giving `inductInfo`, `ctorInfo`, `recInfo`) and quotients (`quotDecl`, giving
`quotInfo`) are checked in `Inductive.lean` (docs/kernel.md sections 5 and 6).
-/
import Std.Data.HashMap
import Pirx.Kernel.Term

namespace Pirx.Kernel

/-- How eagerly a definition unfolds when two different constants meet in
`≡`: the one with the greater height is unfolded first (Lean's hints). -/
inductive ReducibilityHints where
  | opaque
  | abbrev
  | regular (height : Nat)
  deriving Inhabited, BEq

def ReducibilityHints.height : ReducibilityHints → Nat
  | .regular h => h
  | _ => 0

/-- Lean's `compare`: negative means unfold the first, positive the second. -/
def ReducibilityHints.compare : ReducibilityHints → ReducibilityHints → Int
  | .regular a, .regular b => if a == b then 0 else if a > b then -1 else 1
  | .opaque, .opaque | .abbrev, .abbrev => 0
  | .opaque, _ => 1
  | _, .opaque => -1
  | .abbrev, _ => -1
  | _, .abbrev => 1

structure ConstantVal where
  name : Name
  levelParams : List Name
  type : Expr
  deriving Inhabited

structure AxiomVal extends ConstantVal

structure DefinitionVal extends ConstantVal where
  value : Expr
  hints : ReducibilityHints

structure TheoremVal extends ConstantVal where
  value : Expr

structure OpaqueVal extends ConstantVal where
  value : Expr

/-- A checked inductive type. `type` is `(pi params (pi indices (sort L)))`. -/
structure InductiveVal extends ConstantVal where
  numParams : Nat
  numIndices : Nat
  /-- Constructor names, in order. -/
  ctors : List Name
  /-- Some constructor has a recursive field. -/
  isRec : Bool
  /-- `L` is `0` for every value of the level parameters (otherwise it is
  never `0`: a level that may be either is refused). -/
  inProp : Bool

/-- One constructor, no indices, no recursive field: record η applies (and,
with no field, any two values are equal). -/
def InductiveVal.isRecordLike (v : InductiveVal) : Bool :=
  v.ctors.length == 1 && v.numIndices == 0 && !v.isRec

structure ConstructorVal extends ConstantVal where
  induct : Name
  /-- Position among the constructors of `induct`. -/
  cidx : Nat
  numParams : Nat
  numFields : Nat

/-- The ι rule of one constructor: `rhs` is the closed term
`fn ps motive minors fields => minor fields ihs`, with the recursor's level
parameters free. -/
structure RecursorRule where
  ctor : Name
  numFields : Nat
  rhs : Expr

structure RecursorVal extends ConstantVal where
  induct : Name
  numParams : Nat
  numIndices : Nat
  numMinors : Nat
  rules : List RecursorRule
  /-- K-like reduction: a type in `Prop` with one constructor without fields. -/
  k : Bool

/-- Position of the major premise: after the parameters, the motive, the minor
premises and the indices. -/
def RecursorVal.majorIdx (v : RecursorVal) : Nat :=
  v.numParams + 1 + v.numMinors + v.numIndices

inductive QuotKind where
  | type | ctor | lift | ind
  deriving BEq, Inhabited

structure QuotVal extends ConstantVal where
  kind : QuotKind

/-- A checked constant. -/
inductive ConstantInfo where
  | axiomInfo (val : AxiomVal)
  | defnInfo (val : DefinitionVal)
  | thmInfo (val : TheoremVal)
  | opaqueInfo (val : OpaqueVal)
  | inductInfo (val : InductiveVal)
  | ctorInfo (val : ConstructorVal)
  | recInfo (val : RecursorVal)
  | quotInfo (val : QuotVal)

namespace ConstantInfo

def toConstantVal : ConstantInfo → ConstantVal
  | axiomInfo v => v.toConstantVal
  | defnInfo v => v.toConstantVal
  | thmInfo v => v.toConstantVal
  | opaqueInfo v => v.toConstantVal
  | inductInfo v => v.toConstantVal
  | ctorInfo v => v.toConstantVal
  | recInfo v => v.toConstantVal
  | quotInfo v => v.toConstantVal

def name (c : ConstantInfo) : Name := c.toConstantVal.name
def levelParams (c : ConstantInfo) : List Name := c.toConstantVal.levelParams
def type (c : ConstantInfo) : Expr := c.toConstantVal.type

/-- The hints of a constant that δ may unfold; `none` for every other kind
(axioms, theorems, opaque constants never unfold). -/
def unfoldHints? : ConstantInfo → Option ReducibilityHints
  | defnInfo v => some v.hints
  | _ => none

end ConstantInfo

/-- An inductive type submitted for checking (a single family, as in M1).
`type` is the type of the family including its `numParams` parameters as
leading `pi`s; each constructor type also starts with the parameters. -/
structure InductiveDecl where
  name : Name
  levelParams : List Name
  numParams : Nat
  type : Expr
  ctors : List (Name × Expr)

/-- A declaration submitted to the kernel. -/
inductive Declaration where
  | axiomDecl (val : AxiomVal)
  | defnDecl (val : DefinitionVal)  -- `hints` is recomputed by the kernel
  | thmDecl (val : TheoremVal)
  | opaqueDecl (val : OpaqueVal)
  | inductDecl (val : InductiveDecl)
  /-- The quotient constants `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
  | quotDecl

/-- Arithmetic on literals computed by the kernel (docs/kernel-format.md,
round 2, "Literals"). -/
inductive NatOp where
  | add | sub | mul | div | mod | pow | gcd | land | lor | xor | shiftLeft | shiftRight
  | beq | ble
  deriving BEq, Inhabited

def NatOp.ofName? : Name → Option NatOp
  | "Nat.add" => some .add
  | "Nat.sub" => some .sub
  | "Nat.mul" => some .mul
  | "Nat.div" => some .div
  | "Nat.mod" => some .mod
  | "Nat.pow" => some .pow
  | "Nat.gcd" => some .gcd
  | "Nat.land" => some .land
  | "Nat.lor" => some .lor
  | "Nat.xor" => some .xor
  | "Nat.shiftLeft" => some .shiftLeft
  | "Nat.shiftRight" => some .shiftRight
  | "Nat.beq" => some .beq
  | "Nat.ble" => some .ble
  | _ => none

/-- The operation returns a `Bool` rather than a `Nat`. -/
def NatOp.isPred : NatOp → Bool
  | .beq | .ble => true
  | _ => false

/-- The checked constants. Only `addDecl` (in `Infer.lean`) extends it. -/
structure Environment where
  private mk ::
  constants : Std.HashMap Name ConstantInfo := {}
  /-- `Nat` is the inductive type with exactly `Nat.zero : Nat` and
  `Nat.succ : Nat -> Nat`: literals read as unary numbers. -/
  natUnary : Bool := false
  /-- `Bool` is the inductive type with exactly `Bool.false` and `Bool.true`. -/
  boolCtors : Bool := false
  /-- Constants whose applications to two literals compute; each was checked
  to have the right type when it was declared. -/
  natOps : Std.HashMap Name NatOp := {}

instance : Inhabited Environment := ⟨{}⟩

namespace Environment

def empty : Environment := {}

def find? (env : Environment) (n : Name) : Option ConstantInfo := env.constants[n]?

def contains (env : Environment) (n : Name) : Bool := env.constants.contains n

/-- Unchecked insertion; the checker is the only caller. -/
protected def insert (env : Environment) (c : ConstantInfo) : Environment :=
  { env with constants := env.constants.insert c.name c }

/-- Unchecked; set by the checker after verifying the shape of `Nat`. -/
protected def setNatUnary (env : Environment) : Environment := { env with natUnary := true }

/-- Unchecked; set by the checker after verifying the shape of `Bool`. -/
protected def setBoolCtors (env : Environment) : Environment := { env with boolCtors := true }

/-- Unchecked; set by the checker after verifying the type of `n`. -/
protected def addNatOp (env : Environment) (n : Name) (op : NatOp) : Environment :=
  { env with natOps := env.natOps.insert n op }

def natOp? (env : Environment) (n : Name) : Option NatOp := env.natOps[n]?

def findInduct? (env : Environment) (n : Name) : Option InductiveVal :=
  match env.find? n with
  | some (.inductInfo v) => some v
  | _ => none

def findCtor? (env : Environment) (n : Name) : Option ConstructorVal :=
  match env.find? n with
  | some (.ctorInfo v) => some v
  | _ => none

end Environment

abbrev LocalContext := Std.HashMap Nat LocalDecl

/-- Why the kernel refused something. Terms are given as data; the text layer
prints them (with the local context of the exception for free variables). -/
inductive KernelError where
  | unknownConstant (name : Name)
  | alreadyDeclared (name : Name)
  | duplicateLevelParam (name : Name)
  | undefinedLevelParam (name : Name)
  | levelArgCount (name : Name) (expected actual : Nat)
  | declHasFreeVars (name : Name)
  | looseBVar
  | unknownFVar (id : Nat)
  | typeExpected (term type : Expr)
  | funExpected (func funcType : Expr)
  | appTypeMismatch (app expected actual : Expr)
  | letTypeMismatch (name : Name) (expected actual : Expr)
  | declTypeMismatch (name : Name) (expected actual : Expr)
  | theoremNotProp (name : Name) (type : Expr)
  | literalType (typeName : Name)
  | outOfSteps
  | termTooDeep
  | termTooLarge
  | levelTooComplex
  | recursionTooDeep
  | other (msg : String)
  deriving Inhabited

/-- A kernel error together with the local context it was raised in. -/
structure KernelException where
  err : KernelError
  lctx : LocalContext := {}
  deriving Inhabited

end Pirx.Kernel
