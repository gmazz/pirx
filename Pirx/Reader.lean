/-
Reader entry point (M0). Contract: docs/reader.md.
This file is a stub; the reader agent replaces the body of `read` and adds
`Pirx/Reader/Lexer.lean` and `Pirx/Reader/Parser.lean`.
-/
import Pirx.Tree

namespace Pirx

structure ReadError where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

def read (_src : String) (_file : String := "<input>") : Except ReadError (Array Tree) :=
  .error { pos := { line := 1, col := 1 }, msg := "reader not implemented" }

end Pirx
