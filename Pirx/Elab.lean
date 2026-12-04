/-
The elaborator, round 1 (M1 step 6). Contract: docs/elab.md.

Turns the trees of one module, after name resolution, into kernel
declarations, each checked by the kernel.

`Pirx/Elab/Basic.lean`: types, metavariables, unification.
`Pirx/Elab/Core.lean`: the round's `core` (`core.pk`, embedded).
`Pirx/Elab/TypeDecl.lean`: unions, records, distinct types, aliases, tuples.
`Pirx/Elab/Pattern.lean`: patterns and the compilation of `match`.
`Pirx/Elab/Term.lean`: expressions and definitions.
-/
import Pirx.Elab.Term

namespace Pirx

structure ElabResult where
  env : Pirx.Kernel.Environment
  /-- One line per module-level definition, `NAME : TYPE`. -/
  lines : Array String
  /-- The elaborator's final state (types, constructors and field names,
  definitions and their kernel names), for the interpreter. -/
  state : Elab.St

abbrev ElabError := Elab.ElabError

namespace Elab

/-- Every symbol of a tree. -/
def symbolsOf (t : Tree) : Array String := go 10000 t #[]
where
  go : Nat → Tree → Array String → Array String
    | 0, _, acc => acc
    | n + 1, t, acc => match t with
      | .sym _ x => acc.push x
      | .list _ items => items.foldl (fun a i => go n i a) acc
      | _ => acc

/-- Definitions ordered so that, as far as the names they mention tell, each
comes after what it uses (shadowing is ignored; elaboration on demand still
decides). This keeps the nesting of on-demand elaboration shallow. -/
def dependencyOrder (trees : Array Tree) (order : Array (String × Pos)) : Array (String × Pos) := Id.run do
  let names : Std.HashSet String := order.foldl (fun s (n, _) => s.insert n) {}
  let mut deps : Std.HashMap String (Array String) := {}
  for t in trees do
    let (d, _) := unwrapDecl 100 t false
    if let .list _ (.sym _ "def" :: .sym _ n :: rest) := d then
      let syms := rest.foldl (fun acc r => acc ++ symbolsOf r) #[]
      deps := deps.insert n (syms.filter fun x => names.contains x && x != n)
  let pos : Std.HashMap String Pos := order.foldl (fun m (n, p) => m.insert n p) {}
  let mut out : Array (String × Pos) := #[]
  let mut done : Std.HashSet String := {}
  for (root, _) in order do
    if done.contains root then continue
    -- iterative depth-first search, post-order
    let mut stack : Array (String × Nat) := #[(root, 0)]
    let mut onStack : Std.HashSet String := ({} : Std.HashSet String).insert root
    for _ in [0:10000000] do
      match stack.back? with
      | none => break
      | some (n, i) =>
        let ds := deps[n]?.getD #[]
        if h : i < ds.size then
          stack := stack.pop.push (n, i + 1)
          let m := ds[i]
          if !done.contains m && !onStack.contains m then
            stack := stack.push (m, 0)
            onStack := onStack.insert m
        else
          stack := stack.pop
          onStack := onStack.erase n
          if !done.contains n then
            done := done.insert n
            out := out.push (n, pos[n]?.getD {})
  return out

def elabModule (trees : Array Tree) : M Unit := do
  let order ← collectModule trees
  declareTypes trees
  for (n, p) in dependencyOrder trees order do
    let _ ← ensureDef fuel0 p n
  -- record defaults are checked even when no record value uses them
  for rk in (← get).records do
    if let some { kind := .record _ dflts, .. } := ((← get).inds[rk]? : Option IndDecl) then
      for key? in dflts do
        if let some key := key? then
          let _ ← ensureDef fuel0 {} key
  checkUntypedConstants order
  for (n, _) in order do
    match (← get).defs[n]? with
    | some (.defn sig) =>
      let line := s!"{n} : {← showSig sig}"
      modify fun s => { s with lines := s.lines.push line }
    | some (.untyped _) =>
      modify fun s => { s with lines := s.lines.push s!"{n} : untyped number" }
    | _ => pure ()

end Elab

/-- Elaborate the resolved trees of one module. -/
def «elab» (trees : Array Tree) : Except ElabError (ElabResult × Array Warning) := do
  let st ← match Elab.initState with
    | .ok st => pure st
    | .error m => throw { pos := {}, msg := s!"cannot load core: {m}", internal := true }
  let ((), st) ← (Elab.elabModule trees).run st
  return ({ env := st.env, lines := st.lines, state := st }, st.warnings)

end Pirx
