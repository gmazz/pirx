/-
Provisional list of `core` names, used by name resolution until `core` is
written in Pirx (PLAN M1 step 14). Names come from the spec's text and
examples. Add a name here when the spec uses it; do not add library names that
programs are expected to define or import (`read_pdb`, `lj`, ...).
-/
namespace Pirx.Resolve.Prelude

/-- Types and type constructors. -/
def types : List String := [
  "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
  "f16", "bf16", "f32", "f64", "Real", "nat", "char", "str",
  "Type", "Prop", "Fin", "Range",
  "IO", "Rand", "Ctx", "Result", "Option", "Error", "List", "Map", "Set",
  "Ref", "Key", "Device", "Policy", "Logger", "Mesh", "Model",
  "vec2", "vec3", "vec4", "mat3", "mat4"]

/-- Constructors; these are recognized in patterns. -/
def constructors : List String := [
  "true", "false", "Ok", "Err", "Some", "None"]

/-- Traits. Their members are listed in `values`. -/
def traits : List String := [
  "Num", "Ord", "Eq", "Float", "Integral", "Index", "Show", "Hash", "From",
  "MatMul", "Diff", "Assoc"]

/-- Namespaces: nothing after the root of a dotted name is checked. -/
def namespaces : List String := [
  "prim", "target", "stablehlo", "tree", "core", "stats", "linalg", "fft"]

/-- Functions, constants and trait members. -/
def values : List String := [
  -- trait members and arithmetic
  "add", "sub", "mul", "div", "neg", "zero", "one", "eq", "lt", "le", "matmul",
  "abs", "sqrt", "exp", "log", "pow", "sin", "cos", "tanh", "floor", "ceil",
  "min", "max", "pi",
  "bit_and", "bit_or", "bit_not", "xor", "shl", "shr", "rotl", "rotr",
  "checked_add", "checked_mul",
  -- arrays
  "sum", "prod", "mean", "all", "any", "count", "dot", "norm", "norm2", "outer",
  "map", "fold", "scan", "filter", "filter_at", "where_at", "group", "capped",
  "zip", "concat", "split", "reshape", "transpose", "rev", "sort", "top_k",
  "gather", "scatter", "select", "slice", "tabulate", "fill", "iterate",
  "update", "logsumexp", "clamp_index", "wrap_index", "rebase", "mask", "compose",
  -- differentiation
  "grad", "value_and_grad", "jvp", "vjp",
  -- randomness and context
  "key", "uniform", "normal", "categorical", "permutation", "context",
  "cpu", "gpu", "tpu",
  -- effects, errors, host
  "print", "panic", "expect", "or_else", "spawn", "await", "open", "close",
  -- proofs
  "refl",
  -- compile time
  "to_density", "log_density"]

def all : List String := types ++ constructors ++ traits ++ namespaces ++ values

end Pirx.Resolve.Prelude
