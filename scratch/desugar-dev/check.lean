/-
Structural checks for the desugar pass. Run from the project root:
  lake env lean --run scratch/desugar-dev/check.lean
1. positions of new nodes (def, generated fn, _k, typed bare parameter);
2. over the spec blocks and every successful case in cases.txt:
   no `paren` outside quote/macro/extern/trait/by, every node has a position,
   desugar is idempotent on its own output, and the expression walk (hole
   resolution) changes nothing on trees with no paren and no hole.
-/
import Pirx.Reader
import Pirx.Desugar
open Pirx

def pstr (p : Pos) : String := s!"{p.line}:{p.col}"

partial def dump : Tree → String
  | .sym p n => s!"{n}@{pstr p}"
  | .num p n => s!"{n}@{pstr p}"
  | .str p _ => s!"str@{pstr p}"
  | .chr p _ => s!"chr@{pstr p}"
  | .list p xs => s!"(@{pstr p} " ++ " ".intercalate (xs.map dump) ++ ")"

partial def allPos : Tree → Bool
  | .list p xs => p.line > 0 && xs.all allPos
  | t => t.pos.line > 0

def frozen : List String := ["quote", "macro", "extern", "trait", "by"]

/-- A `paren` node outside the regions the pass leaves alone. -/
partial def hasParen : Tree → Bool
  | .list _ (.sym _ h :: xs) =>
    if frozen.contains h then false else h == "paren" || xs.any hasParen
  | .list _ xs => xs.any hasParen
  | _ => false

/-- Any `paren` or `_` anywhere. -/
partial def hasParenOrHole : Tree → Bool
  | .sym _ "_" => true
  | .list _ (.sym _ "paren" :: _) => true
  | .list _ xs => xs.any hasParenOrHole
  | _ => false

/-- Any `:=` node (a possible definition the walk would normalize). -/
partial def hasAssign : Tree → Bool
  | .list _ (.sym _ ":=" :: _) => true
  | .list _ xs => xs.any hasAssign
  | _ => false

def run (src : String) : Except String (Array Tree × Array Tree) := do
  let ins ← (read src "<check>").mapError (·.msg)
  let outs ← (desugar ins).mapError (·.msg)
  return (ins, outs)

def nth! (t : Tree) (i : Nat) : Tree :=
  match t with
  | .list _ xs => xs.getD i default
  | _ => default

def expect (ok : IO.Ref Nat) (bad : IO.Ref Nat) (what : String) (c : Bool) : IO Unit := do
  if c then ok.modify (· + 1) else
    bad.modify (· + 1)
    IO.println s!"FAIL: {what}"

def splitCases (txt : String) : List String :=
  (txt.splitOn "\n").filterMap fun line =>
    if line.isEmpty || line.startsWith "#" then none
    else
      let parts := line.splitOn " ⟹ "
      let src := (parts.headD "").splitOn "\t" |>.headD ""
      some (String.intercalate "\n" (src.splitOn "↵"))

def main : IO UInt32 := do
  let ok ← IO.mkRef 0
  let bad ← IO.mkRef 0
  -- 1. positions
  match run "y := (f _ (g _))" with
  | .ok (ins, outs) =>
    let assign := ins[0]!
    let paren := nth! assign 2
    let inner := nth! (nth! paren 1) 2
    let d := outs[0]!
    let fn := nth! d 5
    expect ok bad "def at := position" (d.pos == assign.pos)
    expect ok bad "fn at paren position" (fn.pos == paren.pos && (nth! fn 1).pos == paren.pos)
    let firstHole := nth! (nth! paren 1) 1
    let body := nth! fn 2
    expect ok bad "_1 at hole position" ((nth! body 1).pos == firstHole.pos)
    let innerFn := nth! body 2
    expect ok bad "inner fn at inner paren position" (innerFn.pos == inner.pos)
    expect ok bad "inner _1 at inner hole position"
      ((nth! (nth! innerFn 2) 1).pos == (nth! (nth! inner 1) 1).pos)
    IO.println (dump d)
  | .error e => expect ok bad s!"position case 1: {e}" false
  match run "y := a[_, j]" with
  | .ok (ins, outs) =>
    let idx := nth! ins[0]! 2
    let fn := nth! outs[0]! 5
    expect ok bad "index fn at index position" (fn.pos == idx.pos)
    expect ok bad "index _1 at hole" ((nth! (nth! fn 2) 2).pos == (nth! idx 2).pos)
    IO.println (dump outs[0]!)
  | .error e => expect ok bad s!"position case 2: {e}" false
  match run "y := x |> pow _ 2" with
  | .ok (ins, outs) =>
    let stage := nth! (nth! ins[0]! 2) 2
    let fn := nth! (nth! outs[0]! 5) 2
    expect ok bad "stage fn at stage position" (fn.pos == stage.pos)
    IO.println (dump outs[0]!)
  | .error e => expect ok bad s!"position case 3: {e}" false
  match run "var x: f32\nf x (a b: T) := x" with
  | .ok (ins, outs) =>
    let head := nth! (ins[1]!) 1
    let ps := nth! outs[1]! 2
    expect ok bad "typed bare param at name position" ((nth! ps 1).pos == (nth! head 1).pos)
    expect ok bad "split param at : position" ((nth! ps 2).pos == (nth! head 2).pos)
    IO.println (dump outs[1]!)
  | .error e => expect ok bad s!"position case 4: {e}" false
  -- 2. corpus checks
  let mut srcs : List (String × String) := []
  for f in (← System.FilePath.readDir "scratch/reader-dev/spec") do
    srcs := srcs ++ [(f.fileName, ← IO.FS.readFile f.path)]
  let cases := splitCases (← IO.FS.readFile "scratch/desugar-dev/cases.txt")
  srcs := srcs ++ cases.map (fun s => (s, s))
  let mut tested := 0
  for (name, src) in srcs do
    match run src with
    | .error _ => pure ()
    | .ok (ins, outs) =>
      tested := tested + 1
      expect ok bad s!"no paren: {name}" (!outs.any hasParen)
      expect ok bad s!"positions: {name}" (outs.all allPos)
      expect ok bad s!"one output per input: {name}" (ins.size == outs.size)
      match desugar outs with
      | .ok again =>
        let same := again.size == outs.size && (again.zip outs).all fun (a, b) => a.eqv b
        expect ok bad s!"idempotent: {name}" same
      | .error e => expect ok bad s!"idempotent (error {e.msg}): {name}" false
      for t in outs do
        match Desugar.resolveHoles t with
        | .ok t' => expect ok bad s!"holes no-op on output: {name}" (t'.eqv t)
        | .error e => expect ok bad s!"holes no-op on output (error {e.msg}): {name}" false
      for t in ins do
        if !hasParenOrHole t && !hasAssign t then
          match Desugar.resolveHoles t with
          | .ok t' => expect ok bad s!"holes no-op on input: {name}" (t'.eqv t)
          | .error e => expect ok bad s!"holes no-op on input (error {e.msg}): {name}" false
  IO.println s!"sources desugared: {tested}"
  IO.println s!"checks ok={← ok.get} failed={← bad.get}"
  return if (← bad.get) == 0 then 0 else 1
