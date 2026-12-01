import Pirx.Reader
import Pirx.Desugar

open Pirx

def usage : String :=
  "usage: pirx read FILE       print the tree of each top-level form\n" ++
  "       pirx desugar FILE    print the trees after hole and signature desugaring"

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

def runDesugar (path : String) : IO UInt32 := do
  let some src ← readSource path | return 1
  match Pirx.read src path with
  | .error e => fail path e.pos e.msg
  | .ok trees =>
    match Pirx.desugar trees with
    | .ok out => printTrees out
    | .error e => fail path e.pos e.msg

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", path] => runRead path
  | ["desugar", path] => runDesugar path
  | _ =>
    IO.eprintln usage
    return 2
