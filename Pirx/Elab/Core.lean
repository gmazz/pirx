/-
Elaborator, part 2: the round's `core` (docs/elab.md, "`core` for this
round"). `core.pk` is embedded in the binary and run through the kernel text
format once per elaboration; this file says what programs see of it.
-/
import Pirx.Elab.Basic

namespace Pirx.Elab

open Pirx.Kernel (Expr Level Environment)

-- core.pk digest: 7eabf0fe2463cecf
-- (written by scratch/elab-dev/gen_core.py: Lake does not track `include_str`,
-- so regenerating core.pk changes this line and rebuilds this file)
def coreSource : String := include_str "core.pk"

/-- The environment of `core.pk`. -/
def loadCore : Except String Environment := do
  match Pirx.Kernel.Text.parse coreSource with
  | .error (p, m) => throw s!"core.pk:{p.line}:{p.col}: {m}"
  | .ok cmds =>
    let mut st : Pirx.Kernel.Text.State := {}
    for c in cmds do
      match Pirx.Kernel.Text.runCommand st c with
      | .ok st' => st := st'
      | .error (p, m) => throw s!"core.pk:{p.line}:{p.col}: {m}"
    return st.env

/-- Integer types: name, kernel name, bits, signed. -/
def intTypes : List (String × String × Nat × Bool) :=
  [("i8", "I8", 8, true), ("i16", "I16", 16, true), ("i32", "I32", 32, true), ("i64", "I64", 64, true),
   ("u8", "U8", 8, false), ("u16", "U16", 16, false), ("u32", "U32", 32, false), ("u64", "U64", 64, false)]

def floatTypes : List (String × String) := [("f32", "F32"), ("f64", "F64"), ("Real", "Real")]

/-- Types a program may name, without parameters. -/
def coreTypes : List (String × Ty) :=
  [("bool", .con "Bool" []), ("nat", .con "Nat" []), ("str", .con "String" []),
   ("Type", .sort false), ("Prop", .sort true)] ++
  intTypes.map (fun (n, k, _, _) => (n, .con k [])) ++
  floatTypes.map (fun (n, k) => (n, .con k []))

/-- `core` names known to name resolution that are outside this round. -/
def outOfRound : List String :=
  ["f16", "bf16", "char", "Fin", "Range", "IO", "Rand", "Ctx", "Error", "List", "Map", "Set",
   "Ref", "Key", "Device", "Policy", "Logger", "Mesh", "Model", "vec2", "vec3", "vec4", "mat3", "mat4"]

def intInfo? (k : String) : Option (String × Nat × Bool) :=
  (intTypes.find? (·.2.1 == k)).map fun (n, _, w, s) => (n, w, s)

def isFloatKName (k : String) : Bool := floatTypes.any (·.2 == k)

/-- The parameter types and result type of `prim.NAME` (docs/elab.md, the
`prim` tables of rounds 1 and 3). -/
def primType? (name : String) : Option (List Ty × Ty) := do
  match name.splitOn "_" with
  | [op, ty] =>
    let bool : Ty := .con "Bool" []
    let str : Ty := .con "String" []
    if ty == "str" then
      if ["eq", "lt", "le"].contains op then return ([str, str], bool)
      if op == "append" then return ([str, str], str)
      if op == "len" then return ([str], .con "Nat" [])
      none
    if ty == "bool" then
      if op == "eq" then return ([bool, bool], bool)
      if op == "show" then return ([bool], str)
      none
    -- number types: (kernel name, integer?, signed?)
    let (kt, isInt, signed) ← if ty == "nat" then some ("Nat", true, false)
      else match intTypes.find? (·.1 == ty) with
        | some (_, k, _, s) => some (k, true, s)
        | none => match floatTypes.find? (·.1 == ty) with
          | some (_, k) => some (k, false, true)
          | none => none
    let t : Ty := .con kt []
    if ["add", "sub", "mul", "div"].contains op then return ([t, t], t)
    if ["eq", "lt", "le"].contains op then return ([t, t], bool)
    if op == "mod" && isInt then return ([t, t], t)
    if op == "neg" && signed then return ([t], t)
    if op == "show" then return ([t], str)
    none
  | _ => none

/-- The signature of `prim.NAME`. -/
def primSigP? (name : String) (ix iy : Nat) : Option Sig := do
  let (args, res) ← primType? name
  let ps : List Param := [{ name := "x", fvar := ix, ty := .tuple [], implicit := false },
    { name := "y", fvar := iy, ty := .tuple [], implicit := false }]
  let params := (ps.zip args).map fun (p, t) => { p with ty := t }
  return { params := params.toArray, result := res, head := .const s!"prim.{name}" [], named := false,
           what := s!"prim.{name}" }

/-- The signature of `prim.NAME`, with fresh parameter variables. -/
def primSig? (name : String) : M (Option Sig) := do
  let ix ← freshFVar "x" (.tuple [])
  let iy ← freshFVar "y" (.tuple [])
  return primSigP? name ix iy

/-- The initial state: the kernel environment of `core`, its types, its
unions and its values. -/
def initState : Except String St := do
  let env ← loadCore
  let mut st : St := { env }
  for (n, t) in coreTypes do
    st := { st with types := st.types.insert n (.done (.prim t)), globals := st.globals.insert n .type }
  for (n, k, _, _) in intTypes do
    st := { st with display := st.display.insert k n }
  for (n, k) in floatTypes do
    st := { st with display := st.display.insert k n }
  st := { st with display := ((st.display.insert "Bool" "bool").insert "Nat" "nat").insert "String" "str" }
  -- the built-in type of `core.kernel` (docs/core-kernel.md)
  st := { st with display := st.display.insert "Kernel.Env" "kernel.Env" }
  -- bool and the unit type, for patterns
  let boolD : IndDecl :=
    { kname := "Bool", display := "bool", params := #[], paramNames := #[], kind := .builtin,
      ctors := #[{ name := "false", kname := "Bool.false", fields := #[], named := false, recs := #[] },
                 { name := "true", kname := "Bool.true", fields := #[], named := false, recs := #[] }] }
  st := { st with inds := st.inds.insert "Bool" boolD }
  let unitD : IndDecl :=
    { kname := "Unit", display := "()", params := #[], paramNames := #[], kind := .builtin,
      ctors := #[{ name := "()", kname := "Unit.unit", fields := #[], named := false, recs := #[] }] }
  st := { st with inds := st.inds.insert "Unit" unitD }
  let g := ((st.globals.insert "false" (.ctor "Bool" 0)).insert "true" (.ctor "Bool" 1)).insert "refl" .refl
  st := { st with globals := g }
  -- Option and Result, with their type parameters as free variables
  let a := st.nextFVar
  let e := a + 1
  let a2 := a + 2
  st := { st with nextFVar := a + 3 }
  let fi := st.fvarInfo.insert a { name := "a", ty := .sort false }
  let fi := fi.insert e { name := "e", ty := .sort false }
  let fi := fi.insert a2 { name := "a", ty := .sort false }
  st := { st with fvarInfo := fi }
  let va : Ty := .var a "a" false
  let ve : Ty := .var e "e" false
  let va2 : Ty := .var a2 "a" false
  let optD : IndDecl :=
    { kname := "Option", display := "Option", params := #[a], paramNames := #["a"], kind := .union,
      ctors := #[{ name := "Some", kname := "Option.Some", fields := #[("", va)], named := false, recs := #[false] },
                 { name := "None", kname := "Option.None", fields := #[], named := false, recs := #[] }] }
  st := { st with inds := st.inds.insert "Option" optD }
  let resD : IndDecl :=
    { kname := "Result", display := "Result", params := #[e, a2], paramNames := #["e", "a"], kind := .union,
      ctors := #[{ name := "Ok", kname := "Result.Ok", fields := #[("", va2)], named := false, recs := #[false] },
                 { name := "Err", kname := "Result.Err", fields := #[("", ve)], named := false, recs := #[false] }] }
  st := { st with inds := st.inds.insert "Result" resD }
  let ty := (st.types.insert "Option" (.done (.ind "Option"))).insert "Result" (.done (.ind "Result"))
  let mut g := st.globals
  for (n, x) in [("Option", GEntry.type), ("Result", .type), ("Some", .ctor "Option" 0),
      ("None", .ctor "Option" 1), ("Ok", .ctor "Result" 0), ("Err", .ctor "Result" 1)] do
    g := g.insert n x
  st := { st with types := ty, globals := g }
  return st

end Pirx.Elab
