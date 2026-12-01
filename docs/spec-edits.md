# Spec edits approved on 2026-12-01

Changes to make in the Pirx specification (Draft 0.2), by section. Each was
approved after the reader and its tests exposed a gap. The local Markdown copy
has not been edited; the spec lives in the Claude doc.

## Section 2, lexical structure

- **Characters:** escapes are the same as in strings, plus `\'`. `'('` is the
  character `(`; any other `'(` starts a quote.
- **Placeholder:** `...` is an expression that reads normally and fails type
  checking with "not implemented".
- **Layout:** a line ending in `:`, `:=`, `do` or `by` opens an indented block.
  An `extern` head is followed by an indented block of clauses. Any other
  deeper-indented row that is not a continuation is an error.
- **Continuation:** a row continues the previous one when it begins with a
  binary operator other than `-` (including `and` and `or`), or with `|`,
  `where` or `deriving`.
- **Spacing matters in three places**, not two. Add: `:=` with no space on
  either side is a named argument (`step atoms dt:=0.001`); `:=` with spaces
  binds. A row is a binding when it has a spaced `:=`, or `+=` and its
  relatives, outside brackets.
- **Array literal elements:** an operator with spaces on both sides, or on
  neither, continues the element, so `[a + b c]` has two elements. Only `-` has
  the asymmetric rule. A newline inside a literal is plain space. `[]` is the
  empty array, of type `[0] t`.
- **Trailing commas** are allowed in braces and parameter lists, nowhere else.

## Section 3, syntax

- **Operator table:** `not` moves to its own level between the comparisons and
  `and`. `not a == b` is `not (a == b)`; `not a and b` is `(not a) and b`.
  Unary `-` stays where it is.
- **Prefix operators on the right:** a prefix operator may start the right
  operand of any binary operator: `a ^ -b` is `a ^ (-b)`, `a * -b` is
  `a * (-b)`, while `-a ^ b` stays `-(a ^ b)`.
- **Negation as an argument:** `f -x y` is `f (-x) y`. The negation takes only
  the next argument with its fields and indices. `-f x` at the start of an
  expression is `-(f x)`.
- **No chaining:** operators with no associativity do not chain; `a < b < c`
  and `a .. b .. c` are errors.
- **Named argument value** is a single operand: `f a:=1 + 2` is `(f a:=1) + 2`.
- **Punctuation paragraph:** `:` no longer "pairs a key with a value inside
  braces". It has two roles: it gives a type after a name, and it opens a body.
- **Holes:** tuple parentheses are a boundary: `(_, a)` is `fn x: (x, a)`.
- **Type positions:** add "after `:` in a brace field". A type position accepts
  any expression, since a result type can be a proposition. There, a bracket
  group directly followed by another operand is an array type and takes
  everything to its right as its element type; otherwise it is an array
  literal. So `Rand [n] f32` passes one argument, and an array type that is not
  the last argument is parenthesized: `Result ([n] f32) e`.
- **Quote:** the contents of `'( )` are read as a statement, so a macro can
  quote a definition.

## Sections 4, 5, 18: braces

Values in braces use `:=`; `:` in braces always introduces a type.

- Record value: `{pos := p, vel := v}` (was `{pos: p, vel: v}`).
- Enum-indexed array: `{H := 1.008, C := 12.011, N := 14.007, O := 15.999}`.
- Record type: `record { pos: [3] f32, eps: f32 := 1 }` (unchanged).
- Implicit parameters: `zeros {n: nat}`, supplied as `zeros {n := 5}` (unchanged).
- Manifest: `package := { name := "md-tools", version := "0.3.0", ... }`.
- Section 20: the `mass` literal changes spelling.

## Sections 6, 7, 10: `where`

- A `where` after a body belongs to the body:
  `softmax x := e / sum e where e := ...` binds `e` inside the body.
- Trait requirements are written only after a result type
  (`sum (x: [n] t) : t where Num t := ...`). Without a result type,
  requirements are left to inference.

## Second batch, approved later on 2026-12-01

- **Section 2, layout:** `then`, `else` and `=>` at the end of a row also open
  an indented block, so multi-row `if` branches and match arms work.
- **Section 2, escapes:** strings and characters also accept `\r` and `\0`.
- **Section 3, type positions:** `cast` is the one exception to "an array type
  takes everything to its right": `cast [n] f32 x` is `cast ([n] f32) x`.
- **Sections 6 and 7, `where`:** several `where` rows after one body are
  siblings; each binds a name for the body.

Consequences of the rules, to state in the spec so they do not surprise:

- `x: [n]` reads `[n]` as an array literal; an array type always has an element
  type after the brackets.
- There is no one-element tuple: `(a,)` is an error.
- A `deriving` row attaches to the declaration row it follows.

## Still open, raised by the shape solver

- **Empty slices and ranges.** `x[1..] - x[..-1]` is typed `[n-1]`, but for
  `n = 0` the slice `x[1..]` runs past the end. The 3-point stencil gives
  `Range 1 (n-1)`, which for `n = 1` has `lo > hi`. Are these empty, or errors?
- **Arrays of different sizes in one shifted definition.** The upper bound is
  the minimum of two sizes, which is not a linear size expression.
