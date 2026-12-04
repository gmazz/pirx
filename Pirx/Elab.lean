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

/-! ### Modules (docs/elab.md, round 4) -/

/-- How a `use` row imports: `use M`, `use M (a, b)`, `use M as f`. -/
inductive ImportForm where
  | all
  | only (names : List String)
  | alias (name : String)
  deriving Inhabited

structure ImportRow where
  path : String
  form : ImportForm
  /-- One of the implicit rows that every non-`core` module starts with: the
  `core` layer, below the module's own names and its imports. -/
  core : Bool := false
  deriving Inhabited

/-- What importers see of an elaborated module. -/
structure ModuleIface where
  path : String
  /-- The public names, in order, and what each means. -/
  names : Array String := #[]
  entries : Std.HashMap String GEntry := {}
  defs : Std.HashMap String DefSt := {}
  types : Std.HashMap String TypeSt := {}
  /-- Public record types, by kernel name. -/
  records : Array String := #[]
  /-- The defaults of the fields of the module's record types, by key. -/
  defaults : Array (String × DefSt) := #[]
  deriving Inhabited

/-- The tables every module starts from: the round's `core` types, `bool`,
`Option`, `Result`, `refl`. -/
structure Base where
  globals : Std.HashMap String GEntry
  types : Std.HashMap String TypeSt
  deriving Inhabited

def Base.ofState (st : St) : Base := { globals := st.globals, types := st.types }

/-- Make the public name `n` of `iface` visible as `key`. -/
def importEntry (iface : ModuleIface) (key n : String) : M Unit := do
  match iface.entries[n]? with
  | some .defn =>
    let some d := iface.defs[n]? | return
    modify fun s => { s with globals := s.globals.insert key .defn, defs := s.defs.insert key d,
                             types := s.types.erase key }
  | some .type =>
    let some t := iface.types[n]? | return
    modify fun s => { s with globals := s.globals.insert key .type, types := s.types.insert key t,
                             defs := s.defs.erase key }
  | some (.ctor k i) =>
    modify fun s => { s with globals := s.globals.insert key (.ctor k i), types := s.types.erase key,
                             defs := s.defs.erase key }
  | _ => pure ()

/-- The names the imports give the current module: the `core` layer first,
then the explicit imports over it (the module's own names come over both, in
`collectModule`). Every public name of an imported module `M` is also
reachable as `M.name`. -/
def setupImports (rows : Array (ImportRow × ModuleIface)) : M Unit := do
  let mut coreRoots : Std.HashSet String := {}
  let mut roots : Std.HashSet String := {}
  let mut names : Std.HashSet String := {}
  for layer in [true, false] do
    for (row, iface) in rows do
      if row.core != layer then continue
      for n in iface.names do importEntry iface s!"{row.path}.{n}" n
      let root := (row.path.splitOn ".").headD row.path
      if layer then coreRoots := coreRoots.insert root else roots := roots.insert root
      match row.form with
      | .all =>
        for n in iface.names do
          importEntry iface n n
          if !layer then names := names.insert n
      | .only ns =>
        for n in ns do
          if iface.entries.contains n then
            importEntry iface n n
            if !layer then names := names.insert n
      | .alias a =>
        for n in iface.names do importEntry iface s!"{a}.{n}" n
        if layer then coreRoots := coreRoots.insert a else roots := roots.insert a
      match row.form with
      | .alias _ => pure ()
      | _ =>
        modify fun s =>
          if layer then { s with coreRecords := s.coreRecords ++ iface.records.filter (!s.coreRecords.contains ·) }
          else { s with importRecords := s.importRecords ++ iface.records.filter (!s.importRecords.contains ·) }
      for (k, d) in iface.defaults do
        modify fun s => { s with defs := s.defs.insert k d }
  -- an explicitly imported name hides a `core` namespace of the same name
  let qual := coreRoots.fold (fun acc r => if names.contains r then acc else acc.insert r) roots
  modify fun s => { s with qualRoots := qual }

/-- The interface of the module just elaborated. -/
def interfaceOf (path : String) (trees : Array Tree) : M ModuleIface := do
  let st ← get
  let mut out : ModuleIface := { path }
  for n in Pirx.Resolve.exportsOf trees do
    match st.globals[n]? with
    | some .defn =>
      if let some d@(.defn _) := st.defs[n]? then
        out := { out with names := out.names.push n, entries := out.entries.insert n .defn,
                          defs := out.defs.insert n d }
    | some .type =>
      if let some t@(.done _) := st.types[n]? then
        out := { out with names := out.names.push n, entries := out.entries.insert n .type,
                          types := out.types.insert n t }
    | some (.ctor k i) =>
      out := { out with names := out.names.push n, entries := out.entries.insert n (.ctor k i) }
    | _ => pure ()
  for k in st.records do
    let some d := (st.inds[k]? : Option IndDecl) | continue
    if out.entries[d.display]? == some .type then out := { out with records := out.records.push k }
    if let .record _ dflts := d.kind then
      for key? in dflts do
        if let some key := key? then
          if let some dd := st.defs[key]? then out := { out with defaults := out.defaults.push (key, dd) }
  return out

/-- Elaborate one module of a program in the state left by the modules before
it: its kernel names start with `kprefix`, and `rows` are its imports with
the interfaces of the imported modules (all elaborated already). -/
def elabModuleIn (base : Base) (path kprefix : String) (trees : Array Tree)
    (rows : Array (ImportRow × ModuleIface)) : M ModuleIface := do
  modify fun s => { s with globals := base.globals, types := base.types, defs := {}, records := #[],
                           untypedInfo := {}, untypedUsed := {}, untypedEdges := {}, litUsed := {},
                           lines := #[], warnings := #[], kprefix, ownNames := {}, qualRoots := {},
                           importRecords := #[], coreRecords := #[], aliasTypeNames := {} }
  setupImports rows
  elabModule trees
  interfaceOf path trees

end Elab

/-- The state a program starts from, or the error of `core.pk`. -/
def elabInit : Except ElabError Elab.St :=
  match Elab.initState with
  | .ok st => pure st
  | .error m => throw { pos := {}, msg := s!"cannot load core: {m}", internal := true }

/-- Elaborate one module of a program (docs/elab.md, round 4), after the
modules it imports; see `Elab.elabModuleIn`. -/
def elabStep (st : Elab.St) (base : Elab.Base) (path kprefix : String) (trees : Array Tree)
    (rows : Array (Elab.ImportRow × Elab.ModuleIface)) :
    Except ElabError (Elab.St × Elab.ModuleIface) := do
  let (iface, st) ← (Elab.elabModuleIn base path kprefix trees rows).run st
  return (st, iface)

/-- Elaborate the resolved trees of one module. -/
def «elab» (trees : Array Tree) : Except ElabError (ElabResult × Array Warning) := do
  let st ← match Elab.initState with
    | .ok st => pure st
    | .error m => throw { pos := {}, msg := s!"cannot load core: {m}", internal := true }
  let ((), st) ← (Elab.elabModule trees).run st
  return ({ env := st.env, lines := st.lines, state := st }, st.warnings)

end Pirx
