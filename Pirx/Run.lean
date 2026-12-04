/-
The interpreter, round 1 (M1 step 13). Contract: docs/run.md.

`pirx run FILE` elaborates the module and evaluates `main`.

`Pirx/Run/Code.lean`: the untyped code and run-time values.
`Pirx/Run/Float.lean`: decimal to binary and back, exactly.
`Pirx/Run/Prim.lean`: the native operations.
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

/-- An untyped constant `main` (docs/run.md, "`main`"): elaborated as a
constant without a stated type, so its literals take their defaults. -/
def elabUntypedMain (tree : Tree) (pos : Pos) : Elab.M Unit := do
  let saved ← get
  modify fun s => { s with mvars := #[], lits := #[], checks := #[], recCtx := none, smaller := {},
                           deferArms := false, armLog := #[], defStack := #[("main", false)] }
  let (body, ty) ← Elab.elabExpr Elab.fuel0 [] tree none
  Elab.finalizeDef
  let d : Elab.DefParts :=
    { name := "main", implicits := [], params := [], result := none, requires := [], body := tree, pos }
  let (fparams, res) ← Elab.fixSig d #[] ty
  Elab.declareDef d "m.main" fparams res body
  let sig : Elab.Sig := { params := fparams, result := res, head := .const "m.main" [], what := "main" }
  modify fun s => { s with mvars := saved.mvars, lits := saved.lits, checks := saved.checks,
                           defStack := saved.defStack, defs := s.defs.insert "main" (.defn sig) }

/-- Evaluate `main` and return the text to print (without the final
newline). -/
def runMain (trees : Array Tree) (res : ElabResult) (limit : Option Nat) : Except RunError String := do
  let pos := (mainPos? trees).getD { line := 1, col := 1 }
  let mut st := res.state
  match st.defs["main"]? with
  | some (.defn sig) =>
    if !sig.params.isEmpty then throw (.user pos "`main` must not have parameters")
  | some (.untyped tree) =>
    -- the elaborator may already have declared it at its default type
    if (st.env.find? "m.main").isNone then
      match (elabUntypedMain tree pos).run st with
      | .ok ((), st') => st := st'
      | .error e =>
        if e.internal then throw (.internal e.pos e.msg)
        throw (.user e.pos s!"`main` is not valid at its default type: {e.msg}")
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
