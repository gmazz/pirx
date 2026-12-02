/-
Declarations, the environment of checked constants, and kernel errors
(docs/kernel.md section 2). Part of the trusted kernel.

Shaped after Lean 4: a `Declaration` is what is submitted for checking, a
`ConstantInfo` is what the environment stores. Round 2 adds inductive types
(`inductDecl`, giving `inductInfo`, `ctorInfo`, `recInfo`) and quotients
(`quotDecl`, giving `quotInfo`) as further constructors.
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

/-- A checked constant. -/
inductive ConstantInfo where
  | axiomInfo (val : AxiomVal)
  | defnInfo (val : DefinitionVal)
  | thmInfo (val : TheoremVal)
  | opaqueInfo (val : OpaqueVal)
  -- round 2: inductInfo, ctorInfo, recInfo, quotInfo

namespace ConstantInfo

def toConstantVal : ConstantInfo → ConstantVal
  | axiomInfo v => v.toConstantVal
  | defnInfo v => v.toConstantVal
  | thmInfo v => v.toConstantVal
  | opaqueInfo v => v.toConstantVal

def name (c : ConstantInfo) : Name := c.toConstantVal.name
def levelParams (c : ConstantInfo) : List Name := c.toConstantVal.levelParams
def type (c : ConstantInfo) : Expr := c.toConstantVal.type

/-- The hints of a constant that δ may unfold; `none` for every other kind
(axioms, theorems, opaque constants never unfold). -/
def unfoldHints? : ConstantInfo → Option ReducibilityHints
  | defnInfo v => some v.hints
  | _ => none

end ConstantInfo

/-- A declaration submitted to the kernel. -/
inductive Declaration where
  | axiomDecl (val : AxiomVal)
  | defnDecl (val : DefinitionVal)  -- `hints` is recomputed by the kernel
  | thmDecl (val : TheoremVal)
  | opaqueDecl (val : OpaqueVal)
  -- round 2: inductDecl, quotDecl

def Declaration.toConstantVal : Declaration → ConstantVal
  | .axiomDecl v => v.toConstantVal
  | .defnDecl v => v.toConstantVal
  | .thmDecl v => v.toConstantVal
  | .opaqueDecl v => v.toConstantVal

/-- The checked constants. Only `addDecl` (in `Infer.lean`) extends it. -/
structure Environment where
  private mk ::
  constants : Std.HashMap Name ConstantInfo := {}

instance : Inhabited Environment := ⟨{}⟩

namespace Environment

def empty : Environment := {}

def find? (env : Environment) (n : Name) : Option ConstantInfo := env.constants[n]?

def contains (env : Environment) (n : Name) : Bool := env.constants.contains n

/-- Unchecked insertion; the checker is the only caller. -/
protected def insert (env : Environment) (c : ConstantInfo) : Environment :=
  { env with constants := env.constants.insert c.name c }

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
