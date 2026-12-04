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

/-- Resolve one module of a program whose `core` modules are real
(docs/elab.md, round 4): `env` gives the public names of every module it
imports, `core` ones included; `coreEnv` those of the `core` modules its
implicit rows reach (empty for a `core` module). -/
def resolveModule (trees : Array Tree) (env : ModuleEnv) (coreEnv : ModuleEnv) :
    Except ResolveError (Array Tree × Array Warning) :=
  Resolve.run trees env (some coreEnv)

/-- The public names of a desugared module. -/
def exports (trees : Array Tree) : Array String :=
  Resolve.exportsOf trees

/-- Every module-level name of a desugared module, public or not. -/
def definedNames (trees : Array Tree) : Array String :=
  let types := Resolve.fileTypes trees
  (trees.toList.flatMap (Resolve.formDefs types false Resolve.fuel0)).toArray.map (·.name)

end Pirx
