/-
The uniform tree (spec section 3). Every piece of surface syntax reads into this
type. Positions are carried on every node and are not printed.
-/
namespace Pirx

/-- A source position: 1-based line and column. `0:0` means "no position". -/
structure Pos where
  line : Nat := 0
  col : Nat := 0
  deriving Repr, BEq, Inhabited

inductive Tree where
  | sym (pos : Pos) (name : String)
  | num (pos : Pos) (text : String)
  | str (pos : Pos) (value : String)
  | chr (pos : Pos) (value : Char)
  | list (pos : Pos) (items : List Tree)
  deriving Repr, Inhabited

namespace Tree

def pos : Tree → Pos
  | sym p _ | num p _ | str p _ | chr p _ | list p _ => p

/-- Builders without positions, for tests and generated trees. -/
def mkSym (name : String) : Tree := .sym {} name
def mkNum (text : String) : Tree := .num {} text
def mkList (items : List Tree) : Tree := .list {} items

def escapeChar (c : Char) : String :=
  match c with
  | '\\' => "\\\\"
  | '"' => "\\\""
  | '\n' => "\\n"
  | '\t' => "\\t"
  | '\r' => "\\r"
  | '\x00' => "\\0"
  | c => c.toString

def escapeString (s : String) : String :=
  s.foldl (fun acc c => acc ++ escapeChar c) ""

/-- The printed form used by `pirx read` and by the golden tests. -/
partial def toString : Tree → String
  | sym _ name => name
  | num _ text => text
  | str _ value => "\"" ++ escapeString value ++ "\""
  | chr _ value => "'" ++ (if value == '\'' then "\\'" else escapeChar value) ++ "'"
  | list _ items => "(" ++ " ".intercalate (items.map toString) ++ ")"

instance : ToString Tree := ⟨toString⟩

/-- Structural equality that ignores positions. -/
partial def eqv : Tree → Tree → Bool
  | sym _ a, sym _ b => a == b
  | num _ a, num _ b => a == b
  | str _ a, str _ b => a == b
  | chr _ a, chr _ b => a == b
  | list _ as, list _ bs => as.length == bs.length && (as.zip bs).all (fun (a, b) => eqv a b)
  | _, _ => false

end Tree
end Pirx
