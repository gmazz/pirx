/-
Interpreter: the untyped form that checked kernel terms are translated to,
and run-time values (docs/run.md, "What runs").

Types and proofs are erased: binders of types and proofs disappear, and so
do the arguments given for them. A one-constructor type with one relevant
field and no recursion (integers over `Fin`, `distinct` types, one-field
records) is represented by its field. Constructor values keep every field,
with `erased` in place of a type or proof, so field positions match the
kernel's.
-/
import Std.Data.HashMap
import Pirx.Kernel.Env

namespace Pirx.Run

/-- Integer kinds of the native operations: `nat`, or a fixed width. -/
inductive IntKind where
  | nat
  | fixed (bits : Nat) (signed : Bool)
  deriving BEq, Inhabited, Repr

inductive FKind where
  | f32
  | f64
  deriving BEq, Inhabited, Repr

/-- The built-in functions of `core.kernel` (docs/core-kernel.md), by the
name of their definition in `Pirx/Core/kernel.px`. -/
inductive KFn where
  | empty | load | addDef | addAxiom | check | infer | whnf | normalize | isDefEq | limit
  | names | kind | typeOf | valueOf | levelParams | constructors | show | parse | same | hash
  deriving BEq, Inhabited, Repr

def KFn.ofName? : String → Option KFn
  | "empty" => some .empty | "load" => some .load | "add_def" => some .addDef
  | "add_axiom" => some .addAxiom | "check" => some .check | "infer" => some .infer
  | "whnf" => some .whnf | "normalize" => some .normalize | "is_def_eq" => some .isDefEq
  | "limit" => some .limit | "names" => some .names | "kind" => some .kind
  | "type_of" => some .typeOf | "value_of" => some .valueOf | "level_params" => some .levelParams
  | "constructors" => some .constructors | "show" => some .show | "parse" => some .parse
  | "same" => some .same | "hash" => some .hash
  | _ => none

/-- The number of arguments (all relevant). -/
def KFn.arity : KFn → Nat
  | .empty => 0
  | .names | .show | .hash => 1
  | .load | .limit | .kind | .typeOf | .valueOf | .levelParams | .constructors | .parse | .same => 2
  | .addAxiom | .check | .infer | .whnf | .normalize => 3
  | .addDef | .isDefEq => 4

/-- A value of `kernel.Env`: the kernel environment, the names of its
constants in the order they were added, and the work limit (`kernel.limit`)
that every kernel call on it, and on environments made from it, runs with. -/
structure KEnv where
  env : Pirx.Kernel.Environment := .empty
  names : Array String := #[]
  steps : Option Nat := none
  deriving Inhabited

/-- Native operations (docs/run.md: `nat`, the integer types, floats, `str`
and every `prim` function have a native meaning). -/
inductive PrimOp where
  | iadd (k : IntKind) | isub (k : IntKind) | imul (k : IntKind) | idiv (k : IntKind) | imod (k : IntKind)
  | ineg (k : IntKind) | ieq (k : IntKind) | ilt (k : IntKind) | ile (k : IntKind) | ishow (k : IntKind)
  | fadd (k : FKind) | fsub (k : FKind) | fmul (k : FKind) | fdiv (k : FKind) | fneg (k : FKind)
  | feq (k : FKind) | flt (k : FKind) | fle (k : FKind) | fshow (k : FKind)
  /-- `T.lit NEG MANT ENEG EXP`. -/
  | flit (k : FKind)
  | beqBool | bshow
  | sappend | slen | seq | slt | sle
  -- `Nat` functions of core
  | natSucc | natPred | natIsZero | natBlt | natPow | natGcd | natLand | natLor | natXor
  | natShl | natShr
  /-- `Fin.wrap n x` (the proof is erased): `x mod n`. -/
  | finWrap
  -- helpers of the integer types in core (residues mod 2^bits)
  | intOfNat (bits : Nat) | intToNat | intKey (bits : Nat) | intIsNeg (bits : Nat)
  | intAbs (bits : Nat) | intOfNeg (bits : Nat) | intOfSigned (bits : Nat)
  /-- A function of `core.kernel`. -/
  | kernel (f : KFn)
  deriving Inhabited, Repr

/-- How a recursor application finds its constructor. -/
inductive CaseKind where
  /-- The major premise is a `nat`: 0 is constructor 0, `n + 1` is
  constructor 1 with field `n`. -/
  | nat
  /-- One constructor with one relevant field at `relIdx`: the major premise
  is the field itself. -/
  | newtype (relIdx : Nat)
  /-- A type in `Prop` with one constructor: the major premise is a proof and
  is not evaluated; every field is erased. -/
  | propK
  /-- A type in `Prop` without constructors: never reached. -/
  | absurd
  /-- A constructor value. -/
  | ctor
  deriving Inhabited, Repr

/-- What a `case` needs about the recursor: per constructor the number of
fields and the fields with an induction hypothesis; per minor premise which
of its arguments (fields, then hypotheses) are relevant. -/
structure CaseInfo where
  kind : CaseKind
  numFields : Array Nat
  recFields : Array (Array Nat)
  masks : Array (Array Bool)
  /-- For messages. -/
  name : String
  deriving Inhabited, Repr

inductive Code where
  /-- A local variable: index 0 is the innermost relevant binder. -/
  | var (i : Nat)
  | erased
  | natLit (n : Nat)
  | strLit (s : String)
  | f64Lit (x : Float)
  | f32Lit (x : Float32)
  /-- A module-level constant or function, by its index in the table. -/
  | global (id : Nat)
  /-- A function of `n` arguments (curried at run time). -/
  | lam (n : Nat) (body : Code)
  | app (f : Code) (args : Array Code)
  /-- A native operation with all its arguments. -/
  | prim (op : PrimOp) (args : Array Code)
  /-- A constructor with all its fields. -/
  | ctor (tag : Nat) (fields : Array Code)
  | letE (v : Code) (body : Code)
  /-- A recursor application: the major premise is evaluated, then only the
  chosen minor premise. -/
  | case (info : CaseInfo) (major : Code) (minors : Array Code)
  /-- An internal error at run time. -/
  | fail (msg : String)
  deriving Inhabited

inductive Value where
  | erased
  | nat (n : Nat)
  | str (s : String)
  | f64 (x : Float)
  | f32 (x : Float32)
  | ctor (tag : Nat) (fields : Array Value)
  | clo (arity : Nat) (body : Code) (env : List Value)
  /-- A function applied to fewer arguments than it takes. -/
  | pap (f : Value) (args : Array Value)
  | primFn (op : PrimOp) (arity : Nat) (args : Array Value)
  /-- An induction hypothesis: the recursor applied to a field, computed each
  time it is read (a call in the source). -/
  | susp (info : CaseInfo) (minors : Array Code) (env : List Value) (major : Value)
  /-- A `kernel.Env`. -/
  | kenv (e : KEnv)
  deriving Inhabited

def Value.ofBool (b : Bool) : Value := .ctor (if b then 1 else 0) #[]

def Value.kindName : Value → String
  | .erased => "an erased value"
  | .nat _ => "a number"
  | .str _ => "a string"
  | .f64 _ | .f32 _ => "a float"
  | .ctor .. => "a constructor"
  | .clo .. | .pap .. | .primFn .. => "a function"
  | .susp .. => "a suspended call"
  | .kenv .. => "a kernel environment"

/-- Add `d` to every variable index at least `c`. -/
partial def Code.shift (d c : Nat) : Code → Code
  | .var i => if i ≥ c then .var (i + d) else .var i
  | .lam n b => .lam n (b.shift d (c + n))
  | .app f as => .app (f.shift d c) (as.map (·.shift d c))
  | .prim op as => .prim op (as.map (·.shift d c))
  | .ctor t fs => .ctor t (fs.map (·.shift d c))
  | .letE v b => .letE (v.shift d c) (b.shift d (c + 1))
  | .case i m ms => .case i (m.shift d c) (ms.map (·.shift d c))
  | e => e

end Pirx.Run
