import Pirx.Reader
import Pirx.Desugar
import Pirx.Resolve
import Pirx.Kernel
import Pirx.Elab
import Pirx.Export
import Pirx.Run

open Pirx

def usage : String :=
  "usage: pirx read FILE       print the tree of each top-level form\n" ++
  "       pirx desugar FILE    print the trees after hole and signature desugaring\n" ++
  "       pirx resolve FILE    print the trees after name resolution (warnings on stderr)\n" ++
  "       pirx kernel FILE     check the kernel declarations and commands of a .pk file\n" ++
  "       pirx elab FILE       elaborate FILE and check it with the kernel\n" ++
  "       pirx run [--steps N] FILE  elaborate FILE and print the value of `main`\n" ++
  "       pirx export-lean FILE  write a Lean 4 script in which Lean's kernel checks the .pk file again"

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

/-- Read, desugar and resolve FILE (loading the modules it imports); print
the warnings and return the trees, or print the error and return `none`. -/
def readResolved (path : String) : IO (Option (Array Tree)) := do
  let some trees ← readDesugared path | return none
  let mut env : ModuleEnv := {}
  for (m, pos) in Resolve.usePaths trees do
    if env.contains m then continue
    let file := moduleFile path m
    unless ← file.pathExists do
      let _ ← fail path pos s!"module `{m}` not found (looked for {file})"
      return none
    let some mt ← readDesugared file.toString | return none
    env := env.insert m (Pirx.exports mt)
  match Pirx.resolve trees env with
  | .error e =>
    let _ ← fail path e.pos e.msg
    return none
  | .ok (out, warnings) =>
    for w in warnings do
      IO.eprintln s!"{path}:{w.pos.line}:{w.pos.col}: warning: {w.msg}"
    return some out

/-- `pirx elab FILE` (docs/elab.md): 0 on success, 1 for an error in the
program or a form outside the round, 2 for an internal error. -/
def runElab (path : String) : IO UInt32 := do
  let some trees ← readResolved path | return 1
  match Pirx.«elab» trees with
  | .error e =>
    if e.internal then
      IO.eprintln s!"{path}:{e.pos.line}:{e.pos.col}: internal error: {e.msg}"
      return 2
    else fail path e.pos e.msg
  | .ok (res, warnings) =>
    for w in warnings do
      IO.eprintln s!"{path}:{w.pos.line}:{w.pos.col}: warning: {w.msg}"
    for l in res.lines do
      IO.println l
    return 0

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

/-- `pirx kernel FILE`: run the commands of a kernel text file
(docs/kernel-format.md); `nf` lines on stdout, the first error on stderr. -/
def runKernel (path : String) : IO UInt32 := do
  let some src ← readSource path | return 1
  let (out, err?) := Pirx.Kernel.Text.runFile src
  for line in out do
    IO.println line
  match err? with
  | some (pos, msg) => fail path pos msg
  | none => return 0

/-- `pirx export-lean FILE` (docs/export-lean.md): the Lean script on stdout,
or the first error the exporter reports itself on stderr (status 1). -/
def runExportLean (path : String) : IO UInt32 := do
  let some src ← readSource path | return 1
  match Pirx.Export.exportLean src with
  | .ok script =>
    IO.print script
    return 0
  | .error (pos, msg) => fail path pos msg

/-- `pirx run [--steps N] FILE` (docs/run.md): the value of `main` on stdout;
1 for an error in the program, 2 for an internal error, 3 when the step limit
is reached. -/
def runRun (path : String) (limit : Option Nat) : IO UInt32 := do
  let some trees ← readResolved path | return 1
  match Pirx.«elab» trees with
  | .error e =>
    if e.internal then
      IO.eprintln s!"{path}:{e.pos.line}:{e.pos.col}: internal error: {e.msg}"
      return 2
    else fail path e.pos e.msg
  | .ok (res, warnings) =>
    for w in warnings do
      IO.eprintln s!"{path}:{w.pos.line}:{w.pos.col}: warning: {w.msg}"
    match Pirx.Run.runMain trees res limit with
    | .ok out =>
      let stdout ← IO.getStdout
      stdout.putStr out
      stdout.putStr "\n"
      stdout.flush
      return 0
    | .error (.user pos msg) => fail path pos msg
    | .error (.internal pos msg) =>
      IO.eprintln s!"{path}:{pos.line}:{pos.col}: internal error: {msg}"
      return 2
    | .error .stepLimit =>
      IO.eprintln s!"{path}: error: step limit reached"
      return 3

def parseSteps (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then
    match s.toNat? with
    | some n => if n > 0 then some n else none
    | none => none
  else none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", path] => runRead path
  | ["desugar", path] => runDesugar path
  | ["resolve", path] => runResolve path
  | ["kernel", path] => runKernel path
  | ["elab", path] => runElab path
  | ["export-lean", path] => runExportLean path
  | ["run", path] => runRun path none
  | ["run", "--steps", n, path] =>
    match parseSteps n with
    | some k => runRun path (some k)
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
