/- `pirx-read FILE`: the reader alone, so reader work can be built and tested
without the later passes. Same output as `pirx read FILE`. -/
import Pirx.Reader

open Pirx

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] | ["read", path] =>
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
  | _ =>
    IO.eprintln "usage: pirx-read FILE"
    return 2
