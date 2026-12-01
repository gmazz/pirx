/-
Lexer for the Pirx reader (spec section 2, docs/reader.md).

Produces a flat token array. Every token carries its position and whether
whitespace (or a line break) precedes it. Layout is resolved here: the parser
sees `indent`, `dedent` and `newline` tokens and never looks at columns.

Layout rules:
* Inside `()`, `[]`, `{}` no layout tokens are produced.
* Otherwise the first token of a line is compared with the indentation stack:
  deeper pushes and gives `indent`, equal gives `newline`, shallower pops and
  gives one `dedent` per level followed by `newline`.
* A deeper line is allowed only after a line ending in `:`, `:=`, `do`, `by`,
  `then`, `else` or `=>`, or after an `extern` head; anywhere else it is an
  "unexpected indentation" error.
* A line whose first token is a binary operator other than `-` (or `|`,
  `where`, `deriving`) continues the previous line whatever its indentation:
  it gives no layout token and leaves the indentation stack alone.
-/
import Pirx.Tree

namespace Pirx.Reader

/-- Error raised by the lexer and the parser; `Pirx.read` turns it into `ReadError`. -/
structure Err where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

inductive TokKind where
  | ident | kw | num | str | chr | op | indent | dedent | newline | eof
  deriving BEq, Repr, Inhabited

structure Token where
  kind : TokKind
  /-- Identifier, keyword or operator text; number with `_` removed; decoded
  string or character value. Empty for layout tokens. -/
  text : String
  pos : Pos
  spaceBefore : Bool
  deriving Repr, Inhabited

def keywords : List String :=
  ["type", "record", "distinct", "trait", "impl", "deriving", "macro", "intro",
   "extern", "use", "pub", "partial", "require", "var", "fn", "let", "where",
   "if", "then", "else", "match", "by", "do", "when", "with", "defer", "loop",
   "and", "or", "not", "cast"]

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'
def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def ops2 : List String :=
  ["|>", "|@", ":=", "+=", "-=", "*=", "/=", "==", "!=", "<=", ">=", "->", "=>",
   "..", ";;", "~@"]

def ops1 : List Char :=
  ['.', ',', ':', ';', '(', ')', '[', ']', '{', '}', '+', '-', '*', '/', '%',
   '@', '^', '=', '<', '>', '?', '|', '#', '~']

/-- Operators that continue the previous line when they begin a line. -/
def contOps : List String :=
  ["^", "*", "/", "%", "@", "+", "..", "=", "==", "!=", "<", "<=", ">", ">=",
   "|>", "|@", "|"]

/-- Limit on bracket and block nesting, so the parser's recursion stays bounded. -/
def maxNesting : Nat := 500

def closerOf (s : String) : String :=
  if s == "(" then ")" else if s == "[" then "]" else "}"

def lex (src : String) : Except Err (Array Token) := do
  let cs : Array Char := src.toList.toArray
  let n := cs.size
  let at' (k : Nat) : Char := cs.getD k '\x00'
  let mut i := 0
  let mut line := 1
  let mut col := 1
  let mut toks : Array Token := #[]
  let mut indents : List Nat := [1]
  let mut brackets : List (String × Pos) := []
  let mut lineStart := true
  let mut space := true
  -- the current row contains `extern`, so a deeper next row is its clause block
  let mut rowExtern := false
  while i < n do
    let c := at' i
    let c1 := at' (i + 1)
    if c == '\n' then
      i := i + 1; line := line + 1; col := 1; lineStart := true; space := true
    else if c == ' ' || c == '\r' then
      i := i + 1; col := col + 1; space := true
    else if c == '\t' then
      if lineStart then
        throw { pos := { line, col }, msg := "tab in indentation; use spaces" }
      i := i + 1; col := col + 1; space := true
    else if c == '-' && c1 == '-' then
      while i < n && at' i != '\n' do
        i := i + 1
      space := true
    else if c == '{' && c1 == '-' then
      let start : Pos := { line, col }
      let mut depth := 1
      i := i + 2; col := col + 2
      while i < n && depth > 0 do
        let d := at' i
        let d1 := at' (i + 1)
        if d == '{' && d1 == '-' then
          depth := depth + 1; i := i + 2; col := col + 2
        else if d == '-' && d1 == '}' then
          depth := depth - 1; i := i + 2; col := col + 2
        else if d == '\n' then
          i := i + 1; line := line + 1; col := 1
        else
          i := i + 1; col := col + 1
      if depth > 0 then
        throw { pos := start, msg := "unterminated block comment" }
      space := true
    else
      let pos : Pos := { line, col }
      let mut kind := TokKind.op
      let mut text := ""
      let mut j := i
      if isIdStart c then
        while j < n && isIdChar (at' j) do
          text := text.push (at' j); j := j + 1
        kind := if keywords.contains text then .kw else .ident
      else if c.isDigit then
        kind := .num
        if c == '0' && (c1 == 'x' || c1 == 'X') then
          text := "0x"; j := i + 2
          let mut digits := 0
          while j < n && (isHexDigit (at' j) || at' j == '_') do
            if at' j != '_' then
              text := text.push (at' j); digits := digits + 1
            j := j + 1
          if digits == 0 then
            throw { pos, msg := "malformed number: expected hex digits after '0x'" }
        else
          while j < n && ((at' j).isDigit || at' j == '_') do
            if at' j != '_' then text := text.push (at' j)
            j := j + 1
          if at' j == '.' && (at' (j + 1)).isDigit then
            text := text.push '.'; j := j + 1
            while j < n && ((at' j).isDigit || at' j == '_') do
              if at' j != '_' then text := text.push (at' j)
              j := j + 1
          let e := at' j
          let e1 := at' (j + 1)
          if (e == 'e' || e == 'E') &&
              (e1.isDigit || ((e1 == '+' || e1 == '-') && (at' (j + 2)).isDigit)) then
            text := text.push e; j := j + 1
            if e1 == '+' || e1 == '-' then
              text := text.push e1; j := j + 1
            while j < n && ((at' j).isDigit || at' j == '_') do
              if at' j != '_' then text := text.push (at' j)
              j := j + 1
        if j < n && isIdChar (at' j) then
          throw { pos, msg := "malformed number" }
      else if c == '"' then
        kind := .str
        j := i + 1
        let mut closed := false
        while j < n && !closed do
          let ch := at' j
          if ch == '"' then
            closed := true; j := j + 1
          else if ch == '\n' then
            break
          else if ch == '\\' then
            let esc := at' (j + 1)
            let epos : Pos := { line, col := col + (j - i) }
            if j + 1 >= n || esc == '\n' then
              break
            else if esc == 'n' then text := text.push '\n'
            else if esc == 't' then text := text.push '\t'
            else if esc == 'r' then text := text.push '\r'
            else if esc == '0' then text := text.push '\x00'
            else if esc == '\\' then text := text.push '\\'
            else if esc == '"' then text := text.push '"'
            else
              throw { pos := epos, msg := s!"unknown escape '\\{esc}' in string" }
            j := j + 2
          else
            text := text.push ch; j := j + 1
        if !closed then
          throw { pos, msg := "unterminated string" }
      else if c == '\'' then
        if c1 == '(' && at' (i + 2) != '\'' then
          text := "'"; j := i + 1
        else if c1 == '\\' && at' (i + 3) == '\'' then
          kind := .chr
          let esc := at' (i + 2)
          if esc == 'n' then text := "\n"
          else if esc == 't' then text := "\t"
          else if esc == 'r' then text := "\r"
          else if esc == '0' then text := "\x00"
          else if esc == '\\' then text := "\\"
          else if esc == '"' then text := "\""
          else if esc == '\'' then text := "'"
          else
            throw { pos, msg := s!"unknown escape '\\{esc}' in character literal" }
          j := i + 4
        else if i + 2 < n && c1 != '\'' && c1 != '\n' && c1 != '\\' && at' (i + 2) == '\'' then
          kind := .chr
          text := text.push c1
          j := i + 3
        else
          throw { pos, msg := "malformed character literal (a quote is written '(...) )" }
      else if c == '.' && c1 == '.' && at' (i + 2) == '.' then
        -- `...` is accepted as a placeholder symbol (the spec uses it for elided bodies).
        kind := .ident; text := "..."; j := i + 3
      else
        let two := ("".push c).push c1
        if i + 1 < n && ops2.contains two then
          text := two; j := i + 2
        else if ops1.contains c then
          text := "".push c; j := i + 1
        else
          throw { pos, msg := s!"unexpected character '{c}'" }
      -- layout
      if lineStart && brackets.isEmpty then
        let isCont := (kind == .op && contOps.contains text) ||
          (kind == .kw && (text == "and" || text == "or" || text == "where" || text == "deriving"))
        let lay (k : TokKind) : Token := { kind := k, text := "", pos, spaceBefore := true }
        if isCont && !toks.isEmpty then
          -- a continuation row produces no layout, whatever its indentation
          pure ()
        else if col > indents.headD 1 then
          let prev := toks.back?.getD default
          let opens := (prev.kind == .op && (prev.text == ":" || prev.text == ":=" || prev.text == "=>")) ||
            (prev.kind == .kw && (prev.text == "do" || prev.text == "by" ||
              prev.text == "then" || prev.text == "else"))
          if !(opens || rowExtern) then
            throw { pos, msg := "unexpected indentation (only a line ending in ':', ':=', 'do', 'by', 'then', 'else' or '=>', or an 'extern' head, opens an indented block)" }
          if indents.length > maxNesting then
            throw { pos, msg := "blocks are nested too deeply" }
          indents := col :: indents
          toks := toks.push (lay .indent)
          rowExtern := false
        else
          while indents.headD 1 > col do
            indents := indents.tail
            toks := toks.push (lay .dedent)
          if indents.headD 1 != col then
            throw { pos, msg := "inconsistent indentation: this line matches no enclosing block" }
          if !toks.isEmpty then
            toks := toks.push (lay .newline)
          rowExtern := false
      if kind == .kw && text == "extern" && brackets.isEmpty then
        rowExtern := true
      -- brackets
      if kind == .op then
        if text == "(" || text == "[" || text == "{" then
          if brackets.length > maxNesting then
            throw { pos, msg := "brackets are nested too deeply" }
          brackets := (text, pos) :: brackets
        else if text == ")" || text == "]" || text == "}" then
          match brackets with
          | [] => throw { pos, msg := s!"unmatched '{text}'" }
          | (o, opos) :: rest =>
            if closerOf o != text then
              throw { pos, msg := s!"expected '{closerOf o}' to close '{o}' opened at {opos.line}:{opos.col}, but found '{text}'" }
            brackets := rest
      toks := toks.push { kind, text, pos, spaceBefore := space }
      col := col + (j - i)
      i := j
      lineStart := false
      space := false
  match brackets with
  | (o, opos) :: _ => throw { pos := opos, msg := s!"unclosed '{o}'" }
  | [] => pure ()
  let endPos : Pos := { line, col }
  for _ in indents.tail do
    toks := toks.push { kind := .dedent, text := "", pos := endPos, spaceBefore := true }
  toks := toks.push { kind := .eof, text := "", pos := endPos, spaceBefore := true }
  return toks

end Pirx.Reader
