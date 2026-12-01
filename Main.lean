import Pirx.Reader

open Pirx

def usage : String :=
  "usage: pirx read FILE    print the tree of each top-level form"

def runRead (path : String) : IO UInt32 := do
  let src ← try IO.FS.readFile path catch e =>
    IO.eprintln s!"{path}: error: cannot read file ({e})"
    return 1
  match Pirx.read src path with
  | .ok trees =>
    for t in trees do
      IO.println t.toString
    return 0
  | .error e =>
    IO.eprintln s!"{path}:{e.pos.line}:{e.pos.col}: error: {e.msg}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", path] => runRead path
  | _ =>
    IO.eprintln usage
    return 2
