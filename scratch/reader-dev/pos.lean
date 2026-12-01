import Pirx.Reader
open Pirx
partial def dump : Tree → String
  | .sym p n => s!"{n}@{p.line}:{p.col}"
  | .num p n => s!"{n}@{p.line}:{p.col}"
  | .str p _ => s!"str@{p.line}:{p.col}"
  | .chr p _ => s!"chr@{p.line}:{p.col}"
  | .list p xs => s!"(@{p.line}:{p.col} " ++ " ".intercalate (xs.map dump) ++ ")"
partial def allPos : Tree → Bool
  | .list p xs => p.line > 0 && xs.all allPos
  | t => t.pos.line > 0
#eval match read "f (x: A) :=\n  a[i] + g -x ?\n  (1, 2)" with
  | .ok ts => ts.toList.map dump
  | .error e => [e.msg]
def main : IO Unit := do
  for f in (← System.FilePath.readDir "scratch/reader-dev/spec") do
    match read (← IO.FS.readFile f.path) with
    | .ok ts => IO.println s!"{f.fileName} {ts.all allPos}"
    | .error e => IO.println e.msg
#eval main
