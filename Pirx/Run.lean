/-
The interpreter, round 1 (M1 step 13). Contract: docs/run.md.

`pirx run FILE` elaborates the module and evaluates `main`.

`Pirx/Run/Code.lean`: the untyped code and run-time values.
`Pirx/Run/Float.lean`: decimal to binary and back, exactly.
`Pirx/Run/Prim.lean`: the native operations.
`Pirx/Run/Kernel.lean`: the built-in functions of `core.kernel`.
`Pirx/Run/Translate.lean`: erasure of the checked kernel declarations.
`Pirx/Run/Machine.lean`: the evaluation machine.
`Pirx/Run/Print.lean`: printing by type.
-/
import Pirx.Run.Machine
import Pirx.Run.Print

namespace Pirx.Run

open Pirx.Kernel

inductive RunError where
  /-- An error in the program (status 1). -/
  | user (pos : Pos) (msg : String)
  /-- A compiler bug or something the interpreter cannot run (status 2). -/
  | internal (pos : Pos) (msg : String)
  /-- `--steps` was reached (status 3). -/
  | stepLimit

/-- The position of the module-level definition `main`. -/
def mainPos? (trees : Array Tree) : Option Pos :=
  trees.findSome? fun t =>
    match (Elab.unwrapDecl 100 t false).1 with
    | .list p (.sym _ "def" :: .sym _ "main" :: _) => some p
    | _ => none

/-- Evaluate `main` and return the text to print (without the final
newline). -/
def runMain (trees : Array Tree) (res : ElabResult) (limit : Option Nat) : Except RunError String := do
  let pos := (mainPos? trees).getD { line := 1, col := 1 }
  let st := res.state
  -- `main` is looked for in the root module only, not among its imports
  let own := st.ownNames.contains "main"
  match (if own then st.defs["main"]? else none) with
  | some (.defn sig) =>
    if !sig.params.isEmpty then throw (.user pos "`main` must not have parameters")
  | some (.untyped _) =>
    -- the elaborator declares an untyped constant at its default type
    -- (`i64`, or `Real` with a float literal) when it is valid there
    if (st.env.find? "m.main").isNone then
      throw (.user pos "`main` is not valid at its default type")
  | some _ => throw (.internal pos "`main` is not elaborated")
  | none => throw (.user { line := 1, col := 1 } "the module has no definition `main`")
  let envv := st.env
  let some mainInfo := envv.find? "m.main" | throw (.internal pos "`main` has no kernel declaration")
  let (rootId, globals) ← match translateAll envv "m.main" with
    | .ok r => pure r
    | .error e => throw (.internal pos s!"cannot translate the program: {e}")
  let prog := Program.ofCodes (globals.map (·.code))
  let v ← match execute prog (.global rootId) limit with
    | .ok v => pure v
    | .stepLimit => throw .stepLimit
    | .error e => throw (.internal pos s!"cannot run: {e}")
  -- a `main` of type `str` prints as plain text
  if let (.const "String" [], .str s) := (mainInfo.type, v) then return s
  match TC.run envv [] (fun m => (printValue m st.inds v mainInfo.type).run {}) (limits := trLimits) with
  | .ok (s, _) => return s
  | .error e => throw (.internal pos s!"cannot print the value: {Pirx.Kernel.Text.errorMessage e}")

end Pirx.Run
