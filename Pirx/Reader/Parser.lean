/-
Parser for the Pirx reader (spec section 3, docs/reader.md).

A precedence-climbing parser over the fixed operator table. Types are read by
the same expression parser with the `ty` flag set: in that mode a bracket group
followed by an operand (`[..] t`) is an array type, and `->` is an operator.
-/
import Pirx.Tree
import Pirx.Reader.Lexer

namespace Pirx.Reader
open Pirx

structure PState where
  toks : Array Token
  i : Nat := 0
  /-- Holes seen so far inside the current hole boundary. -/
  holes : Nat := 0
  /-- Type position: `[n] t` is an array type and `->` is an operator. -/
  ty : Bool := false
  /-- Pattern or parameter position: `_` is a wildcard, not a hole. -/
  pat : Bool := false
  /-- Inside parentheses in a type position: a `_` there is a hole, as in an
  expression (docs/elab.md, round 4); a bare `_` in a type is not. -/
  tyParen : Bool := false
  /-- Current expression nesting depth, bounded by `maxDepth`. -/
  depth : Nat := 0
  /-- Reading the binding of a `where`: a further `where` is left to the
  expression that owns the first one, so several `where` are siblings.
  Brackets and indented blocks start afresh. -/
  noWhere : Bool := false

abbrev P := EStateM Err PState

def Token.isOp (t : Token) (s : String) : Bool := t.kind == .op && t.text == s
def Token.isKw (t : Token) (s : String) : Bool := t.kind == .kw && t.text == s

def describe (t : Token) : String :=
  match t.kind with
  | .eof => "end of input"
  | .newline => "end of line"
  | .indent => "indentation"
  | .dedent => "end of block"
  | .str => "string literal"
  | .chr => "character literal"
  | _ => s!"'{t.text}'"

def failAt {α : Type} (p : Pos) (msg : String) : P α := throw { pos := p, msg }

def peekAt (k : Nat) : P Token := do
  let s ← get
  return s.toks.getD (s.i + k) s.toks.back!

def peek : P Token := peekAt 0

def advance : P Unit :=
  modify fun s => if s.i + 1 < s.toks.size then { s with i := s.i + 1 } else s

def next : P Token := do
  let t ← peek
  advance
  return t

def unexpected {α : Type} (t : Token) : P α :=
  failAt t.pos s!"unexpected {describe t}"

def expectOp (s : String) : P Token := do
  let t ← peek
  if t.isOp s then advance; return t
  else failAt t.pos s!"expected '{s}' but found {describe t}"

def expectKw (s : String) : P Token := do
  let t ← peek
  if t.isKw s then advance; return t
  else failAt t.pos s!"expected '{s}' but found {describe t}"

def withTy {α : Type} (b : Bool) (x : P α) : P α := do
  let old := (← get).ty
  modify fun s => { s with ty := b }
  let r ← x
  modify fun s => { s with ty := old }
  return r

def withTyParen {α : Type} (b : Bool) (x : P α) : P α := do
  let old := (← get).tyParen
  modify fun s => { s with tyParen := b }
  let r ← x
  modify fun s => { s with tyParen := old }
  return r

def withPat {α : Type} (b : Bool) (x : P α) : P α := do
  let old := (← get).pat
  modify fun s => { s with pat := b }
  let r ← x
  modify fun s => { s with pat := old }
  return r

def withNoWhere {α : Type} (b : Bool) (x : P α) : P α := do
  let old := (← get).noWhere
  modify fun s => { s with noWhere := b }
  let r ← x
  modify fun s => { s with noWhere := old }
  return r

/-- Run `x` inside a fresh hole boundary; returns the number of holes it saw. -/
def isolateHoles {α : Type} (x : P α) : P (α × Nat) := do
  let old := (← get).holes
  modify fun s => { s with holes := 0 }
  let r ← x
  let h := (← get).holes
  modify fun s => { s with holes := old }
  return (r, h)

def sym (p : Pos) (s : String) : Tree := .sym p s

/-- `(head args...)` positioned at `p`, with the head symbol at `hp`. -/
def nodeAt (p hp : Pos) (head : String) (args : List Tree) : Tree :=
  .list p (.sym hp head :: args)

def node (p : Pos) (head : String) (args : List Tree) : Tree := nodeAt p p head args

inductive Assoc where
  | left | right | none
  deriving BEq

/-- Binding power of prefix `-` (level 5 of the operator table): its operand
takes only `^`. -/
def negPrec : Nat := 80

/-- Binding power of prefix `not`: its own level between the comparisons (40)
and `and` (30), so its operand takes comparisons and everything tighter. -/
def notPrec : Nat := 35

/-- The operator table of spec section 3 (larger binds tighter). -/
def binInfo (t : Token) (ty : Bool) : Option (Nat × Assoc) :=
  if t.kind == .kw then
    if t.text == "and" then some (30, .left)
    else if t.text == "or" then some (20, .left)
    else none
  else if t.kind == .op then
    let s := t.text
    if s == "^" then some (90, .right)
    else if s == "*" || s == "/" || s == "%" || s == "@" then some (70, .left)
    else if s == "+" || s == "-" then some (60, .left)
    else if s == ".." then some (50, .none)
    else if s == "=" || s == "==" || s == "!=" || s == "<" || s == "<=" || s == ">" || s == ">=" then
      some (40, .none)
    else if s == "|>" || s == "|@" then some (10, .left)
    else if s == "->" && ty then some (5, .right)
    else none
  else none

/-- Can this token begin an argument of an application? -/
def startsArg (t : Token) : Bool :=
  match t.kind with
  | .ident | .num | .str | .chr => true
  | .op => t.text == "(" || t.text == "[" || t.text == "{" || t.text == "'" ||
           t.text == "~" || t.text == "~@"
  | _ => false

/-- Number of consecutive plain identifiers starting at token `i`. -/
def identRun (toks : Array Token) (i : Nat) : Nat := Id.run do
  let mut k := 0
  while i + k < toks.size && toks[i + k]!.kind == .ident do
    k := k + 1
  return k

/-- If the upcoming tokens are `a b ... :` with two or more names, return how many. -/
def namesAhead : P (Option Nat) := do
  let s ← get
  let k := identRun s.toks s.i
  if k ≥ 2 && (s.toks.getD (s.i + k) s.toks.back!).isOp ":" then return some k
  else return none

def isOpAssign (t : Token) : Bool :=
  t.kind == .op && (t.text == "+=" || t.text == "-=" || t.text == "*=" || t.text == "/=")

/--
Decide whether the statement starting at token `i` is a definition, signature or
rebinding (true) or a plain expression (false). Looks only at tokens outside
brackets, up to the end of the logical line.
-/
def scanIsDef (toks : Array Token) (i : Nat) : Bool := Id.run do
  let mut j := i
  let mut depth := 0
  while j < toks.size do
    let t := toks[j]!
    match t.kind with
    | .indent | .dedent | .newline | .eof => return false
    | .kw =>
      if depth == 0 && ["fn", "if", "match", "with", "where", "do", "by", "loop", "when",
          "then", "else", "deriving"].contains t.text then
        return false
    | .op =>
      let s := t.text
      if s == "(" || s == "[" || s == "{" then depth := depth + 1
      else if s == ")" || s == "]" || s == "}" then
        if depth == 0 then return false
        depth := depth - 1
      else if depth == 0 then
        if s == ":" || isOpAssign t then return true
        if s == ";" || s == "," || s == "=>" then return false
        if s == ":=" then
          -- only a spaced `:=` binds; `x:=1` is a named argument
          let nxt := toks.getD (j + 1) t
          if t.spaceBefore || nxt.spaceBefore then return true
    | _ => pure ()
    j := j + 1
  return false

/-- The token after the bracket group that opens at token `i`. -/
def afterGroup (toks : Array Token) (i : Nat) : Token := Id.run do
  let mut j := i
  let mut depth := 0
  while j < toks.size do
    let t := toks[j]!
    if t.kind == .op then
      if t.text == "(" || t.text == "[" || t.text == "{" then depth := depth + 1
      else if t.text == ")" || t.text == "]" || t.text == "}" then
        depth := depth - 1
        if depth == 0 then return toks.getD (j + 1) toks.back!
    j := j + 1
  return toks.back!

/-- Can this token begin the element type of an array type? -/
def startsElem (t : Token) : Bool := startsArg t || t.isKw "record"

/-- Limit on expression nesting, so malformed input cannot overflow the stack. -/
def maxDepth : Nat := 2000

mutual

partial def parsePrimary : P Tree := do
  let t ← peek
  match t.kind with
  | .ident =>
    advance
    if t.text == "_" then
      let s ← get
      if !s.pat && (!s.ty || s.tyParen) then set { s with holes := s.holes + 1 }
    return sym t.pos t.text
  | .num => advance; return .num t.pos t.text
  | .str => advance; return .str t.pos t.text
  | .chr => advance; return .chr t.pos (t.text.toList.headD ' ')
  | .kw =>
    if t.text == "record" then
      advance
      let b ← peek
      if !b.isOp "{" then failAt b.pos s!"expected '\{' after 'record' but found {describe b}"
      parseBrace t.pos "record"
    else if t.text == "distinct" then
      advance
      let ty ← parseType
      return node t.pos "distinct" [ty]
    else failAt t.pos s!"unexpected keyword '{t.text}'"
  | .op =>
    if t.text == "(" then parseParen
    else if t.text == "[" then
      -- In a type position a bracket group directly followed by an operand is
      -- an array type; otherwise it is an array literal.
      let s ← get
      if s.ty && startsElem (afterGroup s.toks s.i) then parseArrType false
      else parseArrayLit
    else if t.text == "{" then parseBrace t.pos "brace"
    else if t.text == "'" then
      advance
      let _ ← expectOp "("
      if (← peek).isOp ")" then
        advance
        return node t.pos "quote" [node t.pos "tuple" []]
      let (s, _) ← isolateHoles (withNoWhere false parseStmt)
      let _ ← expectOp ")"
      return node t.pos "quote" [s]
    else if t.text == "~" then
      advance
      let e ← parsePostfix
      return node t.pos "unquote" [e]
    else if t.text == "~@" then
      advance
      let e ← parsePostfix
      return node t.pos "unquote-splice" [e]
    else unexpected t
  | _ => unexpected t

/-- One item of a parenthesized or braced list: an expression, `x: T`,
`a b: T` (a parameter group), `x := v`, or `x: T := v`. The right side of `:`
is always a type. -/
partial def parseItem : P Tree := withNoWhere false do
  let first ← peek
  let e ← match (← namesAhead) with
    | some k =>
      let mut names : Array Tree := #[]
      for _ in [0:k] do
        let t ← next
        names := names.push (sym t.pos t.text)
      pure (node first.pos "names" names.toList)
    | none => parseExpr
  let t ← peek
  if t.isOp ":" then
    advance
    let ty ← parseType
    let r := nodeAt e.pos t.pos ":" [e, ty]
    let t2 ← peek
    if t2.isOp ":=" then
      advance
      let d ← withTy false (withPat false parseExpr)
      return nodeAt e.pos t2.pos ":=" [r, d]
    return r
  else if t.isOp ":=" then
    advance
    let v ← withTy false (withPat false parseExpr)
    return nodeAt e.pos t.pos ":=" [e, v]
  else return e

/-- `( item, ... )`. The flag is true for a tuple: empty, or a comma was seen.
`params`: a parameter list, where a trailing comma is allowed. -/
partial def parseParenItems (params : Bool) : P (List Tree × Bool) := do
  let _ ← expectOp "("
  let mut items : Array Tree := #[]
  let mut tuple := false
  repeat
    let c ← peek
    if c.isOp ")" then
      if tuple && !params then
        failAt c.pos "a trailing ',' is allowed only in braces and parameter lists"
      advance; break
    items := items.push (← parseItem)
    let t ← peek
    if t.isOp "," then
      advance; tuple := true
    else if t.isOp ")" then
      advance; break
    else failAt t.pos s!"expected ',' or ')' but found {describe t}"
  return (items.toList, tuple || items.isEmpty)

/-- Parentheses are a hole boundary, tuple parentheses included: a group or
tuple with a hole of its own is kept as `(paren e)`. -/
partial def parseParen : P Tree := do
  let t ← peek
  let inTy := (← get).ty
  let ((items, tuple), holes) ← isolateHoles (withTyParen inTy (parseParenItems false))
  let e ← if tuple then pure (node t.pos "tuple" items)
    else match items with
      | [e] => pure e
      | _ => pure (node t.pos "tuple" items)
  if holes > 0 then return node t.pos "paren" [e] else return e

/-- `{ item, ... }`: `name: T` gives a type, `name := v` a value, `name: T := v`
a typed field with a default. A trailing comma is allowed. -/
partial def parseBrace (p : Pos) (head : String) : P Tree := do
  let _ ← expectOp "{"
  let mut items : Array Tree := #[]
  repeat
    if (← peek).isOp "}" then advance; break
    items := items.push (← parseItem)
    let t ← peek
    if t.isOp "," then advance
    else if t.isOp "}" then
      advance; break
    else failAt t.pos s!"expected ',' or '}' but found {describe t}"
  return node p head items.toList

partial def parseArrayLit : P Tree := withNoWhere false do
  let open' ← expectOp "["
  let mkRow (r : Array Tree) : Tree := node ((r.getD 0 default).pos) "row" r.toList
  let mkMat (m : Array Tree) : Tree := node ((m.getD 0 default).pos) "mat" m.toList
  let mut cur : Array Tree := #[]
  let mut rows : Array Tree := #[]
  let mut mats : Array Tree := #[]
  let mut sawRow := false
  let mut sawMat := false
  repeat
    let t ← peek
    if t.isOp "]" then
      advance
      if (sawRow || sawMat) && cur.isEmpty then failAt t.pos "empty row in array literal"
      break
    else if t.isOp ";" then
      if cur.isEmpty then failAt t.pos "empty row in array literal"
      advance
      rows := rows.push (mkRow cur); cur := #[]; sawRow := true
    else if t.isOp ";;" then
      if cur.isEmpty then failAt t.pos "empty row in array literal"
      advance
      rows := rows.push (mkRow cur); cur := #[]
      mats := mats.push (mkMat rows); rows := #[]; sawMat := true
    else if t.isOp "," then
      failAt t.pos "array elements are separated by spaces, not ','"
    else
      -- elements are expressions, also inside a type position
      cur := cur.push (← withTy false (withPat false (parseBinary 0 true)))
  if sawMat then
    mats := mats.push (mkMat (rows.push (mkRow cur)))
    return node open'.pos "array" mats.toList
  else if sawRow then
    return node open'.pos "array" (rows.push (mkRow cur)).toList
  else
    return node open'.pos "array" cur.toList

/-- `[ item, ... ]` as an index list or a shape. A fresh hole boundary. -/
partial def parseIndexItems : P (List Tree) := do
  let _ ← expectOp "["
  let (items, _) ← isolateHoles (withTy false <| withNoWhere false do
    let mut items : Array Tree := #[]
    repeat
      let c ← peek
      if c.isOp "]" then
        if !items.isEmpty then
          failAt c.pos "a trailing ',' is allowed only in braces and parameter lists"
        advance; break
      let t ← peek
      let mut e : Tree := default
      if t.isOp ".." then
        advance
        let n ← peek
        let hi ← if n.isOp "]" || n.isOp "," then pure (Tree.list n.pos []) else parseBinary 51 false
        e := node t.pos ".." [.list t.pos [], hi]
      else if t.isOp "<=" then
        advance
        let b ← parseBinary 41 false
        e := node t.pos "<=" [b]
      else
        e ← parseExpr
      let c ← peek
      if c.isOp ":" then
        advance
        let ty ← parseType
        e := nodeAt e.pos c.pos ":" [e, ty]
      items := items.push e
      let t ← peek
      if t.isOp "," then advance
      else if t.isOp "]" then
        advance; break
      else failAt t.pos s!"expected ',' or ']' but found {describe t}"
    return items.toList)
  return items

/-- `[shape] elem` in a type position. -/
partial def parseArrType (atomElem : Bool) : P Tree := do
  let open' ← peek
  let items ← parseIndexItems
  let t ← peek
  if !startsElem t then
    failAt t.pos s!"expected an element type after ']' but found {describe t}"
  let elem ← withTy true (if atomElem then parsePostfix else parseApp false false)
  return node open'.pos "arr" [node open'.pos "shape" items, elem]

partial def parsePostfix : P Tree := do
  let mut e ← parsePrimary
  repeat
    let t ← peek
    if t.isOp "." then
      let n ← peekAt 1
      if n.kind == .ident || n.kind == .kw then
        advance; advance
        e := nodeAt e.pos t.pos "." [e, sym n.pos n.text]
      else if n.kind == .num then
        advance; advance
        e := nodeAt e.pos t.pos "." [e, .num n.pos n.text]
      else failAt n.pos s!"expected a field name after '.' but found {describe n}"
    else if t.isOp "[" && !t.spaceBefore then
      let items ← parseIndexItems
      if items.isEmpty then failAt t.pos "empty index"
      e := nodeAt e.pos t.pos "index" (e :: items)
    else break
  return e

/--
Application by juxtaposition. `splice`: a parenthesized argument is a parameter
list whose items become arguments (definition heads, union alternatives).
`idx`: a bracket list after a space is an index list (definition heads).
-/
partial def parseApp (splice idx : Bool) : P Tree := do
  let t0 ← peek
  let mut head : Tree := default
  let mut args : Array Tree := #[]
  if t0.isKw "cast" then
    advance
    head := sym t0.pos "cast"
    let a ← withTy true (do
      if (← peek).isOp "[" then parseArrType true else parsePostfix)
    args := args.push a
  else
    head ← parsePostfix
  let mk (args : Array Tree) : Tree :=
    if args.isEmpty then head else .list head.pos (head :: args.toList)
  repeat
    let t ← peek
    let n ← peekAt 1
    if t.kind == .ident && n.isOp ":=" && !n.spaceBefore && !(← peekAt 2).spaceBefore then
      advance; advance
      let m ← peek
      let v ← if m.isOp "-" then do
          advance
          let a ← parsePostfix
          pure (node m.pos "neg" [a])
        else parsePostfix
      args := args.push (nodeAt t.pos n.pos ":=" [sym t.pos t.text, v])
    else if splice && t.isOp "(" then
      let (items, _) ← parseParenItems true
      args := args ++ items.toArray
    else if splice && t.isOp "{" then
      args := args.push (← parseBrace t.pos "brace")
    else if idx && t.isOp "[" then
      let items ← parseIndexItems
      if items.isEmpty then failAt t.pos "empty index list"
      return nodeAt head.pos t.pos "index" (mk args :: items)
    else if t.isOp "-" && t.spaceBefore && !n.spaceBefore then
      advance
      let a ← parsePostfix
      args := args.push (node t.pos "neg" [a])
    else if startsArg t then
      args := args.push (← parsePostfix)
    else break
  return mk args

partial def parseUnary (noApp : Bool) : P Tree := do
  let t ← peek
  -- A prefix operator extends as far as its own level allows, wherever it
  -- starts (the start of an expression or the right operand of an operator).
  if t.isOp "-" then
    advance
    let e ← parseBinary negPrec noApp
    return node t.pos "neg" [e]
  if t.isKw "not" then
    advance
    let e ← parseBinary (notPrec + 1) noApp
    return node t.pos "not" [e]
  if t.kind == .kw then
    if t.text == "if" then return ← parseIf
    if t.text == "fn" then return ← parseFn
    if t.text == "match" then return ← parseMatch
    if t.text == "with" then return ← parseWith
    if t.text == "do" then return ← parseDo
    if t.text == "by" then return ← parseBy
    if t.text == "loop" then return ← parseLoop
    if t.text == "when" then return ← parseWhen
  let mut e ← if noApp then parsePostfix else parseApp false false
  repeat
    let q ← peek
    if q.isOp "?" then
      advance
      e := nodeAt e.pos q.pos "?" [e]
    else break
  return e

partial def parseBinary (minPrec : Nat) (noApp : Bool) : P Tree := do
  let d := (← get).depth
  if d > maxDepth then failAt (← peek).pos "expression is nested too deeply"
  modify fun s => { s with depth := d + 1 }
  let lhs ← parseUnary noApp
  let e ← binaryLoop lhs minPrec noApp
  modify fun s => { s with depth := d }
  return e

partial def binaryLoop (lhs0 : Tree) (minPrec : Nat) (noApp : Bool) : P Tree := do
  let mut lhs := lhs0
  repeat
    let t ← peek
    let ty := (← get).ty
    let some (prec, assoc) := binInfo t ty | break
    if prec < minPrec then break
    let n ← peekAt 1
    -- `a -b`: a `-` with a space before and none after is negation, not subtraction
    if t.isOp "-" && t.spaceBefore && !n.spaceBefore then break
    advance
    if t.isOp ".." && (n.isOp "]" || n.isOp "," || n.isOp ")") then
      lhs := nodeAt lhs.pos t.pos ".." [lhs, .list n.pos []]
    else
      let rp := if assoc == .right then prec else prec + 1
      let rhs ← if t.isOp "|>" || t.isOp "|@" then do
          let (r, _) ← isolateHoles (parseBinary rp noApp)
          pure r
        else parseBinary rp noApp
      lhs := nodeAt lhs.pos t.pos t.text [lhs, rhs]
    if assoc == .none then
      let t2 ← peek
      match binInfo t2 ty with
      | some (p2, _) =>
        if p2 == prec then
          failAt t2.pos s!"'{t.text}' and '{t2.text}' do not chain; add parentheses"
      | none => pure ()
  return lhs

/-- An expression, with trailing `where` bindings, which are siblings:
`e where a := 1 where b := 2` is `(where e (:= a 1) (:= b 2))`. In a type
position: a type. -/
partial def parseExpr : P Tree := do
  let e ← parseBinary 0 false
  let st ← get
  if st.ty || st.noWhere then return e
  let w ← peek
  if !w.isKw "where" then return e
  let mut ds : Array Tree := #[]
  repeat
    if !(← peek).isKw "where" then break
    advance
    ds := ds.push (← withNoWhere true parseDef)
  return nodeAt e.pos w.pos "where" (e :: ds.toList)

partial def parseType : P Tree :=
  withTy true (withPat false (withTyParen false (parseBinary 0 false)))

/-- Statements of an indented block: `indent s1 newline s2 ... dedent`. -/
partial def parseBlock : P (List Tree) := withNoWhere false do
  let t ← next
  if t.kind != .indent then failAt t.pos s!"expected an indented block but found {describe t}"
  let stmts ← parseStmts
  let d ← peek
  if d.kind != .dedent then unexpected d
  advance
  return stmts

partial def blockTree (stmts : List Tree) : Tree :=
  match stmts with
  | [s] => s
  | s :: _ => node s.pos "block" stmts
  | [] => .list {} []

/-- An indented block, or an expression on the same line. -/
partial def parseBody : P Tree := do
  if (← peek).kind == .indent then return blockTree (← parseBlock)
  else withTy false (withPat false parseExpr)

/-- An indented block, or one statement on the same line. -/
partial def parseBodyStmts : P (List Tree) := do
  if (← peek).kind == .indent then parseBlock
  else return [← parseStmt]

partial def parseStmts : P (List Tree) := do
  let mut out : Array Tree := #[]
  repeat
    out := out.push (← parseStmt)
    if (← peek).kind == .newline then advance else break
  return out.toList

/-- `else` may follow on the same line or begin the next line. -/
partial def atElse : P Bool := do
  let t ← peek
  if t.isKw "else" then return true
  if t.kind == .newline && (← peekAt 1).isKw "else" then
    advance
    return true
  return false

partial def parseIf : P Tree := do
  let kw ← next
  let c ← parseBinary 0 false
  let _ ← expectKw "then"
  let branch : P Tree := do
    if (← peek).kind == .indent then return blockTree (← parseBlock)
    else parseBinary 0 false
  let a ← branch
  if !(← atElse) then
    let t ← peek
    failAt t.pos s!"expected 'else' but found {describe t} (both branches of 'if' are required)"
  advance
  let b ← branch
  return node kw.pos "if" [c, a, b]

partial def parseFn : P Tree := do
  let kw ← next
  let params ← withPat true do
    let mut ps : Array Tree := #[]
    repeat
      let t ← peek
      if t.isOp ":" then break
      else if t.isOp "(" then
        let (items, _) ← parseParenItems true
        ps := ps ++ items.toArray
      else if t.isOp "{" then
        ps := ps.push (← parseBrace t.pos "brace")
      else if t.kind == .ident then
        advance
        ps := ps.push (sym t.pos t.text)
      else failAt t.pos s!"expected a parameter or ':' but found {describe t}"
    pure ps
  let _ ← expectOp ":"
  let body ← withPat false parseBody
  return node kw.pos "fn" [node kw.pos "params" params.toList, body]

partial def parseArm : P Tree := do
  let pat ← withPat true (parseBinary 0 false)
  let arrow ← expectOp "=>"
  let body ← withPat false parseBody
  return nodeAt pat.pos arrow.pos "=>" [pat, body]

partial def parseMatch : P Tree := do
  let kw ← next
  let part ← peek
  if part.isKw "partial" then advance
  let s ← parseBinary 0 false
  let _ ← expectOp ":"
  let mut arms : Array Tree := #[]
  if (← peek).kind == .indent then
    advance
    repeat
      arms := arms.push (← withNoWhere false parseArm)
      let t ← next
      if t.kind == .dedent then break
      if t.kind != .newline then unexpected t
  else
    arms := arms.push (← parseArm)
  let m := node kw.pos "match" (s :: arms.toList)
  if part.isKw "partial" then return node kw.pos "partial" [m] else return m

partial def parseWith : P Tree := do
  let kw ← next
  let mut binds : Array Tree := #[]
  repeat
    let name ← withPat true parsePostfix
    let eq ← expectOp ":="
    let v ← parseBinary 0 false
    binds := binds.push (nodeAt name.pos eq.pos ":=" [name, v])
    if (← peek).isOp "," then advance else break
  let _ ← expectOp ":"
  let body ← parseBody
  return node kw.pos "with" [node kw.pos "bindings" binds.toList, body]

partial def parseDo : P Tree := do
  let kw ← next
  let stmts ← parseBodyStmts
  return node kw.pos "do" stmts

partial def parseBy : P Tree := do
  let kw ← next
  let mut tactics : Array Tree := #[]
  let line (acc : Array Tree) : P (Array Tree) := do
    let mut acc := acc
    repeat
      acc := acc.push (← parseExpr)
      if (← peek).isOp ";" then advance else break
    return acc
  if (← peek).kind == .indent then
    advance
    repeat
      tactics ← withNoWhere false (line tactics)
      let t ← next
      if t.kind == .dedent then break
      if t.kind != .newline then unexpected t
  else
    tactics ← line tactics
  return node kw.pos "by" tactics.toList

partial def parseLoop : P Tree := do
  let kw ← next
  let mut args : Array Tree := #[]
  repeat
    let t ← peek
    let n ← peekAt 1
    if t.isOp ":" then break
    else if t.kind == .ident && n.isOp ":=" && !n.spaceBefore && !(← peekAt 2).spaceBefore then
      advance; advance
      let v ← parsePostfix
      args := args.push (nodeAt t.pos n.pos ":=" [sym t.pos t.text, v])
    else if startsArg t then
      args := args.push (← parsePostfix)
    else failAt t.pos s!"expected a loop argument or ':' but found {describe t}"
  let _ ← expectOp ":"
  let body ← parseBody
  return node kw.pos "loop" (args.toList ++ [body])

partial def parseWhen : P Tree := do
  let kw ← next
  let c ← parseBinary 0 false
  let _ ← expectOp ":"
  let body := blockTree (← parseBodyStmts)
  if ← atElse then
    advance
    if (← peek).isKw "when" then
      let e ← parseWhen
      return node kw.pos "when" [c, body, e]
    let _ ← expectOp ":"
    let e := blockTree (← parseBodyStmts)
    return node kw.pos "when" [c, body, e]
  return node kw.pos "when" [c, body]

/-- Comma-separated types, as after `where` in a signature or `deriving`. -/
partial def parseTypeList : P (List Tree) := do
  let mut out : Array Tree := #[]
  repeat
    out := out.push (← parseType)
    if (← peek).isOp "," then advance else break
  return out.toList

/--
A definition, signature, binding or rebinding:
`head [: type [where reqs]] [:= body]` or `head OP= body`.
-/
partial def parseDef : P Tree := do
  let st ← get
  let run := identRun st.toks st.i
  let multi := run ≥ 2 && (st.toks.getD (st.i + run) st.toks.back!).isOp ":"
  let h ← withTy false (withPat true (parseApp true true))
  let mut sig := h
  let mut typed := false
  let c ← peek
  if c.isOp ":" then
    advance
    typed := true
    let ty ← parseType
    let t2 ← peek
    let lhs := match h with
      | .list p items =>
        if multi && !t2.isOp ":=" && !t2.isKw "where" then node p "names" items else h
      | _ => h
    sig := nodeAt h.pos c.pos ":" [lhs, ty]
    if t2.isKw "where" then
      advance
      let reqs ← parseTypeList
      sig := nodeAt h.pos t2.pos "where" (sig :: reqs)
  let t ← peek
  if t.isOp ":=" then
    advance
    let b ← parseBody
    return nodeAt h.pos t.pos ":=" [sig, b]
  if !typed && isOpAssign t then
    advance
    let b ← parseBody
    return nodeAt h.pos t.pos t.text [sig, b]
  if typed then return sig
  failAt t.pos s!"expected ':=' but found {describe t}"

partial def parseTypeDecl : P Tree := do
  let kw ← next
  let h ← withTy true (withPat true (parseApp true false))
  if !(← peek).isOp ":=" then return node kw.pos "type" [h]
  advance
  let wrapped := (← peek).kind == .indent
  if wrapped then advance
  if (← peek).isOp "|" then advance
  let mut alts : Array Tree := #[]
  repeat
    let a ← withTy true (withPat true do
      let a ← parseApp true false
      binaryLoop a 0 false)
    alts := alts.push a
    if (← peek).isOp "|" then advance else break
  let decl := node kw.pos "type" (h :: alts.toList)
  if wrapped then
    -- a `deriving` row continues the last alternative row, inside the block
    let decl ← parseDeriving decl
    let d ← next
    if d.kind != .dedent then unexpected d
    return decl
  return decl

partial def parseTraitImpl : P Tree := do
  let kw ← next
  let mut h ← parseType
  let w ← peek
  if w.isKw "where" then
    advance
    let reqs ← parseTypeList
    h := nodeAt h.pos w.pos "where" (h :: reqs)
  let _ ← expectOp ":"
  let body ← parseBodyStmts
  return node kw.pos kw.text (h :: body)

partial def parseExternClause : P Tree := do
  let e ← parseExpr
  let t ← peek
  if t.isOp "=>" then
    advance
    let body ← parseExpr
    match e with
    | .list p (name :: arg :: rest) =>
      let pat := if rest.isEmpty then arg else .list arg.pos (arg :: rest)
      return .list p [name, nodeAt pat.pos t.pos "=>" [pat, body]]
    | _ => failAt t.pos "expected a clause name and a pattern before '=>'"
  match e with
  | .sym p _ => return .list p [e]
  | _ => return e

partial def parseExtern : P Tree := do
  let kw ← next
  let h ← withPat true (parseApp true false)
  let mut sig := h
  let c ← peek
  if c.isOp ":" then
    advance
    let ty ← parseType
    sig := nodeAt h.pos c.pos ":" [h, ty]
  let mut clauses : Array Tree := #[]
  if (← peek).kind == .indent then
    advance
    repeat
      clauses := clauses.push (← parseExternClause)
      let t ← next
      if t.kind == .dedent then break
      if t.kind != .newline then unexpected t
  return node kw.pos "extern" (sig :: clauses.toList)

partial def parseUse : P Tree := do
  let kw ← next
  let path ← parsePostfix
  let t ← peek
  if t.isOp "(" then
    let (items, _) ← withPat true (parseParenItems false)
    return node kw.pos "use" [path, node t.pos "only" items]
  if t.kind == .ident && t.text == "as" then
    advance
    let n ← next
    if n.kind != .ident then failAt n.pos s!"expected a name after 'as' but found {describe n}"
    return node kw.pos "use" [path, node t.pos "as" [sym n.pos n.text]]
  return node kw.pos "use" [path]

partial def parseStmtCore : P Tree := do
  let t ← peek
  if t.isOp "#" then
    advance
    let a ← parseExpr
    let nl ← peek
    if nl.kind != .newline then
      failAt nl.pos s!"expected a definition on the line after the annotation but found {describe nl}"
    advance
    let d ← parseStmt
    return node t.pos "#" [a, d]
  if t.kind == .kw then
    let k := t.text
    if k == "pub" || k == "partial" then
      advance
      let d ← parseStmt
      return node t.pos k [d]
    if k == "use" then return ← parseUse
    if k == "var" then
      advance
      let d ← parseDef
      return node t.pos "var" [d]
    if k == "let" || k == "macro" then
      advance
      let d ← parseDef
      return node t.pos k [d]
    if k == "type" then return ← parseTypeDecl
    if k == "trait" || k == "impl" then return ← parseTraitImpl
    if k == "extern" then return ← parseExtern
    if k == "defer" || k == "require" || k == "intro" then
      advance
      let e ← parseExpr
      return node t.pos k [e]
    return ← parseExpr
  let st ← get
  if scanIsDef st.toks st.i then return ← parseDef
  let e ← parseExpr
  -- `x:=1` at the start of a statement: a named argument with nothing to apply to
  let c ← peek
  let v ← peekAt 1
  if c.isOp ":=" && !c.spaceBefore && !v.spaceBefore then
    let val := if v.kind == .ident || v.kind == .num then v.text else "..."
    match e with
    | .sym _ x =>
      failAt c.pos s!"'{x}:={val}' with no spaces is a named argument and cannot start a statement; to bind, write '{x} := {val}'"
    | _ =>
      failAt c.pos "':=' with no spaces is a named argument and cannot start a statement; to bind, put spaces around it (' := ')"
  return e

/-- `D deriving T1, T2`: wraps the declaration `s` if a `deriving` follows. -/
partial def parseDeriving (s : Tree) : P Tree := do
  let d ← peek
  if d.isKw "deriving" then
    advance
    let traits ← parseTypeList
    return nodeAt s.pos d.pos "deriving" (s :: traits)
  return s

partial def parseStmt : P Tree := do
  let s ← withTy false (withPat false parseStmtCore)
  parseDeriving s

end

def parseProgram : P (Array Tree) := do
  if (← peek).kind == .eof then return #[]
  let stmts ← parseStmts
  let t ← peek
  if t.kind != .eof then unexpected t
  return stmts.toArray

def parse (toks : Array Token) : Except Err (Array Tree) :=
  match parseProgram.run { toks } with
  | .ok r _ => .ok r
  | .error e _ => .error e

end Pirx.Reader
