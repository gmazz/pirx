/-
Loading a program: the root module and every module it imports
(docs/elab.md, round 4, "Loading modules").

`use md.forces` names `md/forces.px` under the root directory (the directory
of the root file), for every module of the program. A module is read,
desugared, resolved and elaborated once, after the modules it imports, in one
elaboration state, so a type or definition reached along two import paths is
one kernel constant. `core.X` modules are the embedded sources of
`Pirx/Core/X.px`; a module that is not a `core` module also imports, in the
`core` layer, the implicit rows of `Resolve.Prelude.implicitRows`, but only
for the `core` modules whose names it mentions, so a program that uses nothing
from `core` does not pay for it.

Kernel names: the root module's definitions are `m.NAME`, those of module
`PATH` are `PATH:NAME` (a `:` never occurs in a name or a module path, so
names of different modules never clash).
-/
import Pirx.Reader
import Pirx.Desugar
import Pirx.Elab
import Pirx.Elab.CoreModules

namespace Pirx.Load

open Pirx.Elab (ImportForm ImportRow ModuleIface)

structure LoadError where
  file : String
  pos : Pos
  msg : String
  internal : Bool := false
  deriving Inhabited

/-- A module read and desugared. -/
structure Module where
  path : String
  file : String
  trees : Array Tree
  isCore : Bool
  exports : Array String
  deriving Inhabited

structure LState where
  rootDir : Option System.FilePath
  rootPath : String
  modules : Std.HashMap String Module := {}
  ifaces : Std.HashMap String ModuleIface := {}
  st : Elab.St
  base : Elab.Base
  /-- Warnings of every module, with its file, in the order found. -/
  warnings : Array (String × Warning) := #[]
  /-- The root module after name resolution. -/
  rootTrees : Array Tree := #[]

abbrev LM := ExceptT LoadError (StateT LState IO)

def fail {α : Type} (file : String) (pos : Pos) (msg : String) (internal := false) : LM α :=
  throw { file, pos, msg, internal }

/-- The file of module `m` under the root directory. -/
def moduleFile (rootDir : Option System.FilePath) (m : String) : System.FilePath :=
  let rel : System.FilePath := System.FilePath.mk ("/".intercalate (m.splitOn ".")) |>.addExtension "px"
  match rootDir with
  | some d => if d.toString.isEmpty then rel else d / rel
  | none => rel

/-- `core.kernel` has a function `names` (docs/core-kernel.md), but the reader
reserves the head `names` for a group of binders, so the desugar pass leaves
`names (env: Env) : T := prim.builtin` as a binding. In a `core` module that
built-in is turned into the definition it stands for. -/
def builtinNamesDef (t : Tree) : Tree :=
  match t with
  | .list p [pb@(.sym _ "pub"), .list q [.sym _ ":=", .list _ [.sym _ ":", .list _ (n@(.sym _ "names") :: ps), r], body]] =>
    match body with
    | .list _ [.sym _ ".", .sym _ "prim", .sym _ "builtin"] =>
      .list p [pb, .list q [.sym q "def", n, .list q (.sym q "params" :: ps), .list q [.sym q "result", r],
        .list q [.sym q "requires"], body]]
    | _ => t
  | t => t

/-- Read and desugar a module's source. -/
def parseModule (path file src : String) (isCore : Bool) : Except LoadError Module := do
  let trees ← match Pirx.read src file with
    | .ok ts => pure ts
    | .error e => throw { file, pos := e.pos, msg := e.msg }
  let trees ← match Pirx.desugar trees with
    | .ok ts => pure ts
    | .error e => throw { file, pos := e.pos, msg := e.msg }
  let trees := if isCore then trees.map builtinNamesDef else trees
  return { path, file, trees, isCore, exports := Pirx.exports trees }

/-- The `use` rows of a desugared module: path, form, position. Malformed rows
are left to name resolution, which reports them. -/
def useRowsOf (trees : Array Tree) : Array (String × ImportForm × Pos) :=
  let rows := trees.toList.flatMap (Resolve.useRows Resolve.fuel0)
  rows.foldl (fun acc r =>
    match Resolve.usePath r with
    | some (parts@(_ :: _), p) =>
      let m := Resolve.joinPath parts
      -- `use core` and `use core.X` for an X that is not a `core` module add
      -- nothing, as in round 1
      if (m == "core" || m.startsWith "core.") && !Resolve.Prelude.coreModules.contains m then acc else
      match r with
      | .list _ [_, _] => acc.push (m, .all, p)
      | .list _ [_, _, .list _ (.sym _ "only" :: xs)] =>
        acc.push (m, .only (xs.filterMap fun | .sym _ n => some n | _ => none), p)
      | .list _ [_, _, .list _ [.sym _ "as", .sym _ a]] => acc.push (m, .alias a, p)
      | _ => acc
    | _ => acc) #[]

/-- Every symbol of the trees. -/
def symbols (trees : Array Tree) : Std.HashSet String :=
  trees.foldl (fun acc t => go 100000 t acc) {}
where
  go : Nat → Tree → Std.HashSet String → Std.HashSet String
    | 0, _, acc => acc
    | n + 1, t, acc => match t with
      | .sym _ x => acc.insert x
      | .list _ items => items.foldl (fun a i => go n i a) acc
      | _ => acc

/-- The paths of the `embed "PATH"` forms of the trees (a module's own
`embed` makes them ordinary calls; reading the file anyway does no harm). -/
def embedPaths (trees : Array Tree) : Array String :=
  trees.foldl (fun acc t => go 100000 t acc) #[]
where
  go : Nat → Tree → Array String → Array String
    | 0, _, acc => acc
    | n + 1, t, acc => match t with
      | .list _ [.sym _ "embed", .str _ path] => if acc.contains path then acc else acc.push path
      | .list _ items => items.foldl (fun a i => go n i a) acc
      | _ => acc

/-- Read the files of a module's `embed` forms (docs/core-kernel.md,
"`embed`"): each path is relative to the directory of the module's file, not
absolute and without `..`; the file must be UTF-8 text. Failures become the
message the elaborator reports at the form. -/
def readEmbeds (file : String) (trees : Array Tree) : IO (Std.HashMap String (Except String String)) := do
  let mut out : Std.HashMap String (Except String String) := {}
  let dir := (System.FilePath.mk file).parent
  for path in embedPaths trees do
    let r ← do
      if path.isEmpty then pure (.error "`embed`: the path is empty")
      else if path.startsWith "/" || (System.FilePath.mk path).isAbsolute then
        pure (.error s!"`embed`: the path `{path}` is absolute; it must be relative to the directory of the module's file")
      else if (path.splitOn "..").length > 1 then
        pure (.error s!"`embed`: the path `{path}` may not contain `..`")
      else
        let full : System.FilePath := match dir with
          | some d => if d.toString.isEmpty then path else d / path
          | none => path
        match ← (IO.FS.readBinFile full).toBaseIO with
        | .error e => pure (.error s!"`embed`: cannot read the file `{path}` ({e})")
        | .ok bytes =>
          match String.fromUTF8? bytes with
          | some text => pure (.ok text)
          | none => pure (.error s!"`embed`: the file `{path}` is not UTF-8 text")
    out := out.insert path r
  return out

/-- Make sure module `m` is read; `file`, `pos`: the `use` row that names it. -/
def ensureRead (m : String) (file : String) (pos : Pos) : LM Module := do
  if let some md := (← get).modules[m]? then return md
  let md ← if m.startsWith "core." || m == "core" then
      match Elab.coreModuleSources.find? (·.1 == m) with
      | some (_, src) =>
        match parseModule m s!"core/{(m.drop 5).toString}.px" src true with
        | .ok md => pure md
        | .error e => throw { e with internal := true }
      | none => fail file pos s!"module `{m}` not found (`core` has no such module)"
    else
      let f := moduleFile (← get).rootDir m
      unless ← f.pathExists do
        fail file pos s!"module `{m}` not found (looked for {f})"
      let src ← match ← (IO.FS.readFile f).toBaseIO with
        | .ok src => pure src
        | .error e => fail file pos s!"cannot read module `{m}` ({f}: {e})"
      match parseModule m f.toString src false with
      | .ok md => pure md
      | .error e => throw e
  modify fun s => { s with modules := s.modules.insert m md }
  return md

/-- The `core` modules a module reaches through its implicit rows: those whose
names it mentions (and does not define or import itself). -/
def implicitCore (md : Module) (explicitNames : Std.HashSet String) : List String :=
  let syms := symbols md.trees
  let own := Pirx.definedNames md.trees
  Resolve.Prelude.coreModules.filter fun c =>
    let tail := (c.drop 5).toString
    (syms.contains "core" && syms.contains tail) ||
      (Resolve.Prelude.implicitNames c).any fun n =>
        syms.contains n && !own.contains n && !explicitNames.contains n

/-- Load, resolve and elaborate module `m` after the modules it imports.
`stack`: the modules being loaded that import it, innermost first. -/
def visit : Nat → String → List String → LM Unit
  | 0, _, _ => throw { file := "", pos := {}, msg := "modules nested too deeply", internal := true }
  | fuel + 1, m, stack => do
    if (← get).ifaces.contains m then return
    let some md := (← get).modules[m]? | throw { file := "", pos := {}, msg := s!"module `{m}` not read", internal := true }
    let rows := useRowsOf md.trees
    -- the modules it imports, each before it
    let mut explicitNames : Std.HashSet String := {}
    for (dep, form, pos) in rows do
      if dep == m then fail md.file pos s!"module `{m}` imports itself"
      if stack.contains dep then
        let cyc := (m :: stack.takeWhile (· != dep)).reverse
        fail md.file pos s!"modules import each other: {" -> ".intercalate (dep :: cyc ++ [dep])}"
      let dmd ← ensureRead dep md.file pos
      visit fuel dep (m :: stack)
      match form with
      | .all => for n in dmd.exports do explicitNames := explicitNames.insert n
      | .only ns => for n in ns do explicitNames := explicitNames.insert n
      | .alias a => explicitNames := explicitNames.insert a
    let cores := if md.isCore then [] else implicitCore md explicitNames
    for c in cores do
      -- only a root file named like a `core` module (`core.lists.px`) can be
      -- on the stack here
      if c == m || stack.contains c then
        fail md.file { line := 1, col := 1 } s!"the module `{c}` has the name of a `core` module"
      let _ ← ensureRead c md.file {}
      visit fuel c (m :: stack)
    -- name resolution
    let s ← get
    let env : ModuleEnv := rows.foldl (fun e (dep, _, _) =>
      match s.modules[dep]? with
      | some d => e.insert dep d.exports
      | none => e) {}
    let coreEnv : ModuleEnv := cores.foldl (fun e c =>
      match s.modules[c]? with
      | some d => e.insert c d.exports
      | none => e) {}
    let (resolved, rws) ← match Pirx.resolveModule md.trees env coreEnv with
      | .ok r => pure r
      | .error e => fail md.file e.pos e.msg (internal := md.isCore)
    modify fun s => { s with warnings := s.warnings ++ rws.map (md.file, ·) }
    -- elaboration
    let s ← get
    let mut irows : Array (ImportRow × ModuleIface) := #[]
    for (dep, form, _) in rows do
      if let some i := s.ifaces[dep]? then irows := irows.push ({ path := dep, form }, i)
    for (c, only?, alias?) in Resolve.Prelude.implicitRows do
      if !cores.contains c then continue
      let some i := s.ifaces[c]? | continue
      let form : ImportForm := match only?, alias? with
        | some ns, _ => .only ns
        | none, some a => .alias a
        | none, none => .all
      irows := irows.push ({ path := c, form, core := true }, i)
    let isRoot := m == s.rootPath && !md.isCore
    let kprefix := if isRoot then "m." else s!"{m}:"
    -- the files of its `embed` forms, read now (when the module is elaborated)
    let embeds ← if md.isCore then pure {} else (readEmbeds md.file resolved : IO _)
    let s ← get
    match Pirx.elabStep { s.st with embeds } s.base m kprefix resolved irows with
    | .error e => fail md.file e.pos e.msg (internal := e.internal || md.isCore)
    | .ok (st, iface) =>
      modify fun s => { s with st, ifaces := s.ifaces.insert m iface,
                               warnings := s.warnings ++ st.warnings.map (md.file, ·),
                               rootTrees := if isRoot then resolved else s.rootTrees }

/-- The result of loading a program. -/
structure Program where
  result : ElabResult
  rootTrees : Array Tree
  warnings : Array (String × Warning)

/-- Load and elaborate the program whose root module is in `file` with
source `src`. On error, the warnings found before it come with the error. -/
def loadProgram (file : String) (src : String) :
    IO (Except (LoadError × Array (String × Warning)) Program) := do
  let fp := System.FilePath.mk file
  let stem := (fp.fileStem.getD file)
  let st ← match Pirx.elabInit with
    | .ok st => pure st
    | .error e => return .error ({ file, pos := e.pos, msg := e.msg, internal := true }, #[])
  let init : LState := { rootDir := fp.parent, rootPath := stem, st, base := Elab.Base.ofState st }
  let act : LM Unit := do
    let md ← match parseModule stem file src false with
      | .ok md => pure md
      | .error e => throw e
    modify fun s => { s with modules := s.modules.insert stem md }
    visit 100000 stem []
  match ← act.run.run init with
  | (.ok (), s) =>
    return .ok { result := { env := s.st.env, lines := s.st.lines, state := s.st },
                 rootTrees := s.rootTrees, warnings := s.warnings }
  | (.error e, s) => return .error (e, s.warnings)

end Pirx.Load
