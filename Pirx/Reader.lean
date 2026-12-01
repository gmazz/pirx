/-
Reader entry point (M0). Contract: docs/reader.md.
The lexer is `Pirx/Reader/Lexer.lean`, the parser `Pirx/Reader/Parser.lean`.
-/
import Pirx.Tree
import Pirx.Reader.Lexer
import Pirx.Reader.Parser

namespace Pirx

structure ReadError where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

def read (src : String) (_file : String := "<input>") : Except ReadError (Array Tree) :=
  match Reader.lex src >>= Reader.parse with
  | .ok trees => .ok trees
  | .error e => .error { pos := e.pos, msg := e.msg }

end Pirx
