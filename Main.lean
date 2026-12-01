import Pirx.Reader
import Pirx.Desugar
import Pirx.Resolve

open Pirx

def usage : String :=
  "usage: pirx read FILE       print the tree of each top-level form\n" ++
  "       pirx desugar FILE    print the trees after hole and signature desugaring\n" ++
  "       pirx resolve FILE    print the trees after name resolution (warnings on stderr)"

def printTrees (trees : Array Tree) : IO UInt32 := do
  for t in trees do
    IO.println t.toString
  return 0

def fail (path : String) (pos : Pos) (msg : String) : IO UInt32 := do
  IO.eprintln s!"{path}:{pos.line}:{pos.col}: error: {msg}"
  return 1

def readSource (path : String) : IO (Option String) := do
  try
    return some (← IO.FS.readFile path)
  catch e =>
    IO.eprintln s!"{path}: error: cannot read file ({e})"
    return none

def runRead (path : String) : IO UInt32 := do
  let some src ← readSource path | return 1
  match Pirx.read src path with
  | .ok trees => printTrees trees
  | .error e => fail path e.pos e.msg

/-- Read and desugar a file; on error print it (with this file's name) and
return `none`. -/
def readDesugared (path : String) : IO (Option (Array Tree)) := do
  let some src ← readSource path | return none
  match Pirx.read src path with
  | .error e =>
    let _ ← fail path e.pos e.msg
    return none
  | .ok trees =>
    match Pirx.desugar trees with
    | .ok out => return some out
    | .error e =>
      let _ ← fail path e.pos e.msg
      return none

def runDesugar (path : String) : IO UInt32 := do
  let some src ← readSource path | return 1
  match Pirx.read src path with
  | .error e => fail path e.pos e.msg
  | .ok trees =>
    match Pirx.desugar trees with
    | .ok out => printTrees out
    | .error e => fail path e.pos e.msg

/-- `use md.forces` in FILE names `md/forces.px` in FILE's directory. -/
def moduleFile (path : String) (m : String) : System.FilePath :=
  let rel : System.FilePath := System.FilePath.mk ("/".intercalate (m.splitOn ".")) |>.addExtension "px"
  match (System.FilePath.mk path).parent with
  | some d => if d.toString.isEmpty then rel else d / rel
  | none => rel

def runResolve (path : String) : IO UInt32 := do
  let some trees ← readDesugared path | return 1
  let mut env : ModuleEnv := {}
  for (m, pos) in Resolve.usePaths trees do
    if env.contains m then continue
    let file := moduleFile path m
    unless ← file.pathExists do
      return ← fail path pos s!"module `{m}` not found (looked for {file})"
    let some mt ← readDesugared file.toString | return 1
    env := env.insert m (Pirx.exports mt)
  match Pirx.resolve trees env with
  | .error e => fail path e.pos e.msg
  | .ok (out, warnings) =>
    for w in warnings do
      IO.eprintln s!"{path}:{w.pos.line}:{w.pos.col}: warning: {w.msg}"
    printTrees out

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", path] => runRead path
  | ["desugar", path] => runDesugar path
  | ["resolve", path] => runResolve path
  | _ =>
    IO.eprintln usage
    return 2
