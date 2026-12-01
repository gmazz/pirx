/-
Name resolution (M1 step 4 and the rest of step 5). Contract: docs/resolve.md.
Runs on desugared trees: checks that every name is bound, auto-binds the
implicit sizes and type variables of each signature (recorded as
`(implicit ...)`), and warns about likely typos among them.

`Pirx/Resolve/Collect.lean`: module-level names, exports, `use` rows.
`Pirx/Resolve/Walk.lean`: scopes and the walk over definitions and expressions.
`Pirx/Resolve/Prelude.lean`: the provisional `core` names.
-/
import Pirx.Resolve.Collect
import Pirx.Resolve.Walk

namespace Pirx

/-- Resolve the desugared trees of one module. `env` gives the public names of
the modules it imports (`core` modules need no entry). -/
def resolve (trees : Array Tree) (env : ModuleEnv := {}) :
    Except ResolveError (Array Tree × Array Warning) :=
  Resolve.run trees env

/-- The public names of a desugared module. -/
def exports (trees : Array Tree) : Array String :=
  Resolve.exportsOf trees

end Pirx
