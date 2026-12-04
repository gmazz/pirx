# Reader contract (M0)

The reader turns source text into trees. It does no name resolution, no hole
resolution and no type checking. Spec sections 2 and 3 are the authority; this
file fixes the tree shapes so the implementation and the tests agree.

## Interface

```lean
Pirx.read (src : String) (file : String := "<input>") : Except ReadError (Array Tree)
```

One tree per top-level form. `pirx read FILE` prints each tree on its own line
with `Tree.toString`, or prints `FILE:LINE:COL: error: MESSAGE` to stderr and
exits with status 1.

## Atoms

| Source | Tree | Notes |
| --- | --- | --- |
| `foo`, `Atom`, `true`, `_` | symbol | printed as is |
| `3`, `0.5`, `1e-6`, `0x1F` | number | source text kept; `_` separators removed (`1_000` prints `1000`) |
| `"a\nb"` | string | printed with quotes; escapes `\\ \" \n \t \r \0` |
| `'a'`, `'\n'`, `'('` | character | printed as `'a'`, `'\n'`, `'('`; escapes `\\ \' \" \n \t \r \0` are read and printed back escaped |

`1..n` is the number `1`, the operator `..` and `n`; a `.` directly followed by
another `.` never belongs to a number.

## Tier 1: fixed tree shapes (golden-tested)

### Expressions

| Source | Tree |
| --- | --- |
| `a + b * c` | `(+ a (* b c))` |
| binary operators | `(OP l r)` with OP one of `^ * / % @ + - .. = == != < <= > >= and or \|> \|@` |
| `-x` (negation) | `(neg x)` |
| `not x` | `(not x)` |
| `not a == b` | `(not (== a b))` |
| `not a and b` | `(and (not a) b)` |
| `a ^ -b` | `(^ a (neg b))` |
| `-a ^ b` | `(neg (^ a b))` |
| `f -x y` | `(f (neg x) y)` |
| `-f x` | `(neg (f x))` |
| `x ?` | `(? x)` |
| `f x y` | `(f x y)` |
| `step atoms dt:=0.001` | `(step atoms (:= dt 0.001))` |
| `p.vel` | `(. p vel)` |
| `md.forces.lj` | `(. (. md forces) lj)` |
| `a[i, j]` | `(index a i j)` |
| `a[_, j]` | `(index a _ j)` |
| `x[1..n]` | `(index x (.. 1 n))` |
| `x[1..]` | `(index x (.. 1 ()))` |
| `x[..n-1]` | `(index x (.. () (- n 1)))` |
| `x[..-1]` | `(index x (.. () (neg 1)))` |
| `0..n` | `(.. 0 n)` |
| `[1 2 3]` | `(array 1 2 3)` |
| `[1 2; 3 4]` | `(array (row 1 2) (row 3 4))` |
| `[(f x) (g y)]` | `(array (f x) (g y))` |
| `{H := 1.0, C := 2.0}` | `(brace (:= H 1.0) (:= C 2.0))` |
| `{pos: [3] f32, eps: f32 := 1}` | `(brace (: pos (arr (shape 3) f32)) (:= (: eps f32) 1))` |
| `[]` | `(array)` |
| `{n:=5}` | `(brace (:= n 5))` |
| `(a + b) * c` | `(* (+ a b) c)` |
| `(a, b)` | `(tuple a b)` |
| `()` | `(tuple)` |
| `(_ * 2)` | `(paren (* _ 2))` |
| `(_, a)` | `(paren (tuple _ a))` |
| `if c then a else b` | `(if c a b)` |
| `fn x: x * 2` | `(fn (params x) (* x 2))` |
| `fn i j: i < j` | `(fn (params i j) (< i j))` |
| `fn (x: A): b` | `(fn (params (: x A)) b)` |
| `'(a + b)` | `(quote (+ a b))` |
| `~x` | `(unquote x)` |
| `~@xs` | `(unquote-splice xs)` |
| `e where x := v` | `(where e (:= x v))` |

Rules:

- Precedence and associativity are the operator table of spec section 3, with
  one change: `not` has its own level between the comparisons (level 9) and
  `and`. Application binds tighter than every operator; `.` and `[ ]` bind
  tighter than application.
- A prefix operator (`-`, `not`) may start the right operand of any binary
  operator; it then extends as far as its own level allows. So `a ^ -b ^ c` is
  `(^ a (neg (^ b c)))`, `a * -b` is `(* a (neg b))` and `a and not b == c` is
  `(and a (not (== b c)))`.
- In argument position (a `-` with a space before and none after, following an
  operand) the negation takes only the next argument with its fields and
  indices: `f -v.x y` is `(f (neg (. v x)) y)`, and `f -x ^ 2` is
  `(^ (f (neg x)) 2)`.
- Operators with "none" associativity do not chain: `a < b < c` and
  `a .. b .. c` are errors.
- Spacing (spec section 2): brackets touching the expression before them index
  it; brackets after a space start an array literal. A `-` with an operand on
  its left is subtraction unless it has a space before it and none after, in
  which case it is negation and starts a new argument or element. A `-` with no
  operand on its left is negation.
- `:=` with no space on either side is a named argument. Any other `:=` binds.
  A named argument's value is a single operand, so `f a:=1 + 2` is
  `(+ (f (:= a 1)) 2)` and `f x:=-1` is `(f (:= x (neg 1)))`. A statement that
  starts with `x:=1` is an error (the message suggests `x := 1`). Inside braces
  `:=` supplies a value whether or not it is spaced.
- A row is a binding when, outside brackets, it has a spaced `:=` or one of
  `+= -= *= /=`; otherwise it is an expression.
- In an array literal an operator with spaces on both sides, or on neither,
  continues the element: `[a + b c]` is `(array (+ a b) c)`. Only `-` has the
  asymmetric rule (`[x -1]` has two elements). A newline inside a literal is
  plain space.
- Braces: `name: T` always reads `T` as a type; `name := v` supplies a value;
  `name: T := v` is a typed field with a default. A trailing comma is allowed
  in braces and in parameter lists, and nowhere else.
- Parentheses are dropped. They are kept as `(paren e)` only when `e` contains
  a `_` that is not inside a deeper boundary (inner parentheses, index brackets,
  or the right operand of `|>` or `|@`). Tuple parentheses are a boundary too:
  `(_, a)` is `(paren (tuple _ a))`; a tuple without such a hole is not wrapped.
- A hole in index brackets or in a pipeline stage stays a bare `_`.

### Types

Type positions are: after `:` in a signature, binding or brace field, on either
side of `->`, on the right of `type` and `distinct`, in a `where` requirement,
and as the first argument of `cast`.

A type position accepts any expression (a result type may be a proposition such
as `rev (rev x) = x`). What changes there is the reading of brackets: a bracket
group directly followed by another operand is an array type, and it takes
everything to its right at application level as its element type; a bracket
group not followed by an operand is an array literal. An array type used as a
type argument must therefore be the last argument or be parenthesized. The one
exception is `cast`: its first argument is a type whose element type is a single
operand, so `cast [n] f32 x` is `(cast (arr (shape n) f32) x)`.

| Source | Tree |
| --- | --- |
| `[n, 3] f32` | `(arr (shape n 3) f32)` |
| `[Element] f32` | `(arr (shape Element) f32)` |
| `[<= cap] t` | `(arr (shape (<= cap)) t)` |
| `[1..n-1] t` | `(arr (shape (.. 1 (- n 1))) t)` |
| `[K, <= n] t` | `(arr (shape K (<= n)) t)` |
| `A -> B -> C` | `(-> A (-> B C))` |
| `(n: nat) -> [n] f32` | `(-> (: n nat) (arr (shape n) f32))` |
| `(a, a) -> a` | `(-> (tuple a a) a)` |
| `Result e a` | `(Result e a)` |
| `IO (Result Error ())` | `(IO (Result Error (tuple)))` |
| `Rand [n] f32` | `(Rand (arr (shape n) f32))` |
| `Result ([n] f32) e` | `(Result (arr (shape n) f32) e)` |
| `[n] Option f32` | `(arr (shape n) (Option f32))` |
| `[n] f32 -> f32` | `(-> (arr (shape n) f32) f32)` |
| `(n: nat, [n] Atom)` | `(tuple (: n nat) (arr (shape n) Atom))` |
| `rev (rev x) = x` (as a result type) | `(= (rev (rev x)) x)` |
| `sum [1 2 3] = 6` (as a result type) | `(= (sum (array 1 2 3)) 6)` |

### Bindings and definitions

| Source | Tree |
| --- | --- |
| `x := e` | `(:= x e)` |
| `f x := e` | `(:= (f x) e)` |
| `c[i, j] := e` | `(:= (index c i j) e)` |
| `p.vel += e` | `(+= (. p vel) e)` (same for `-=`, `*=`, `/=`) |
| `let x := e` | `(let (:= x e))` |
| `let c[i] := e` | `(let (:= (index c i) e))` |
| `x: [n, 3] f32` | `(: x (arr (shape n 3) f32))` |
| `a b: [n] f32` | `(: (names a b) (arr (shape n) f32))` |
| `var x: [n] f32` | `(var (: x (arr (shape n) f32)))` |
| `tol : f64 := 1e-9` | `(:= (: tol f64) 1e-9)` |
| `dot (a b: [n] f32) := sum (a * b)` | `(:= (dot (: (names a b) (arr (shape n) f32))) (sum (* a b)))` |
| `step (atoms, dt: f32 := 0.002) := e` | `(:= (step atoms (:= (: dt f32) 0.002)) e)` |
| `f (x: A) : B := e` | `(:= (: (f (: x A)) B) e)` |
| `sum (x: [n] t) : t where Num t := e` | `(:= (where (: (sum (: x (arr (shape n) t))) t) (Num t)) e)` |
| `transpose (a: [m, n] t) [i, j] := a[j, i]` | `(:= (index (transpose (: a (arr (shape m n) t))) i j) (index a j i))` |
| `use md.forces` | `(use (. md forces))` |
| `softmax (x: [n] f32) := e / sum e where e := exp x` | `(:= (softmax (: x (arr (shape n) f32))) (where (/ e (sum e)) (:= e (exp x))))` |
| `rev_rev (x: [n] t) : rev (rev x) = x := refl` | `(:= (: (rev_rev (: x (arr (shape n) t))) (= (rev (rev x)) x)) refl)` |

A `where` after a body belongs to the body. Several `where` rows after one body
are siblings, in source order:

```
f x := a + b
  where a := 1
  where b := 2
```

reads as `(:= (f x) (where (+ a b) (:= a 1) (:= b 2)))`, and so does the one-row
form `f x := a + b where a := 1 where b := 2`. A `where` with trait requirements
is read only after a result type; requirements without a result type are not
written (they are inferred).

In a definition head, a bracket list after the parameters is an index list even
though a space precedes it.

### Blocks and control

| Source | Tree |
| --- | --- |
| indented block, 2+ statements | `(block s1 s2 ...)` |
| indented block, 1 statement | that statement, no wrapper |
| `do` block | `(do s1 s2 ...)` (always wrapped, even with one statement) |
| `match s:` with arms `P => e` | `(match s (=> P1 e1) (=> P2 e2))` |
| pattern `Circle r` | `(Circle r)` |
| arm `P =>` followed by an indented block | `(=> P body)`, body shaped like any block |
| `if c then` block `else` block | `(if c a b)`, each branch shaped like any block |

Layout (spec section 2): a line ending in `:`, `:=`, `do`, `by`, `then`, `else`
or `=>` opens an indented block, and an `extern` head is followed by an indented clause block.
A deeper-indented row anywhere else, unless it is a continuation, is an
"unexpected indentation" error. Inside parentheses, brackets and braces
newlines are free. A line that begins with a binary operator other than `-`
(this includes `and` and `or`), or with `|`, `where` or `deriving`, continues
the previous line, whatever its indentation. Tabs in indentation are an error.

The contents of `'( )` are read as one statement, so a macro can quote a
definition. `...` is a placeholder symbol that reads as the symbol `...`.

Example:

```
roughness :=
  center
  |> diff
  |> sum
```

reads as `(:= roughness (|> (|> center diff) sum))`.

## Tier 2: shapes chosen by the implementer

`type`, `record`, `distinct`, `trait`, `impl`, `extern` and its clauses, `macro`,
`with`, `when`/`else`, `defer`, `by`, `loop`, `#` annotations, `deriving`,
`match partial`, `;;` in array literals, `pub`, `partial`, `require`.

The implementer picks a shape for each, following "a head applied to arguments",
and adds a table for them below. Tests only require that these forms are
accepted until the shapes are recorded here.

Every row below was produced by `pirx read`.

### Declarations

| Source | Tree |
| --- | --- |
| `type Element := H \| C \| N \| O` | `(type Element H C N O)` |
| `type Result e a := Ok a \| Err e` | `(type (Result e a) (Ok a) (Err e))` |
| `type Shape := Circle (r: f32) \| Rect (w: f32, h: f32)` | `(type Shape (Circle (: r f32)) (Rect (: w f32) (: h f32)))` |
| `type Vec := [3] f32` | `(type Vec (arr (shape 3) f32))` |
| `D deriving Eq, Index` (`D` any declaration) | `(deriving D Eq Index)` |
| `type E :=` with indented rows `A`, `\| B`, then a row `deriving Eq` | `(deriving (type E A B) Eq)` |
| `Atom := record { pos: [3] f32, kind: Element }` | `(:= Atom (record (: pos (arr (shape 3) f32)) (: kind Element)))` |
| `record { eps: f32 := 1 }` | `(record (:= (: eps f32) 1))` |
| `Meters := distinct f32` | `(:= Meters (distinct f32))` |
| `trait Num a:` with body lines `add : (a, a) -> a`, `zero : a` | `(trait (Num a) (: add (-> (tuple a a) a)) (: zero a))` |
| `impl Num f32:` with body lines `add := prim.add_f32`, `zero := 0` | `(impl (Num f32) (:= add (. prim add_f32)) (:= zero 0))` |
| `impl Num ([s] t) where Num t:` ... | `(impl (where (Num (arr (shape s) t)) (Num t)) ...)` |
| `macro unless (c, body) := e` | `(macro (:= (unless c body) e))` |
| `pub D` | `(pub D)` |
| `partial D` | `(partial D)` |
| `pub partial D` | `(pub (partial D))` |
| `#lower stablehlo.dot_general` on the line before `D` | `(# (lower (. stablehlo dot_general)) D)` |
| `#keep_tree` on the line before `D` | `(# keep_tree D)` |
| two annotation lines `#a` then `#b` before `D` | `(# a (# b D))` |
| `require checked` | `(require checked)` |
| `intro name` | `(intro name)` |
| `use md.forces (lj, coulomb)` | `(use (. md forces) (only lj coulomb))` |
| `use md.forces as f` | `(use (. md forces) (as f))` |
| `zeros {n: nat} : [n] f32` | `(: (zeros (brace (: n nat))) (arr (shape n) f32))` |
| `zeros {n := 5}` | `(zeros (brace (:= n 5)))` |
| `lj (r: f32, eps sigma: f32 := 1) := e` | `(:= (lj (: r f32) (:= (: (names eps sigma) f32) 1)) e)` |
| `c[i: Fin n] := e` | `(:= (index c (: i (Fin n))) e)` |
| `(n, atoms) := e` | `(:= (tuple n atoms) e)` |

A union alternative's payload list is spliced into the alternative, as a
parameter list is spliced into a definition head. A type with one alternative
and a type alias have the same shape. `deriving` wraps the whole declaration
it follows, whatever its kind; when the alternatives of a `type` are an
indented block, a `deriving` row after them (at any indentation) wraps the
whole `type`.

### extern

```
extern lapack.gesv (a: [n, n] f64, b: [n] f64) : [n] f64
  symbol    "dgesv_"
  pure
  check     x => norm (a @ x - b) <= 1e-8 * norm b
```

reads as `(extern SIG CLAUSE ...)`:

```
(extern (: ((. lapack gesv) (: a (arr (shape n n) f64)) (: b (arr (shape n) f64))) (arr (shape n) f64))
        (symbol "dgesv_") (pure) (check (=> x (<= (norm (- (@ a x) b)) (* 1e-8 (norm b))))))
```

Each clause is `(name arg ...)`; a clause with no argument is `(name)`; a
clause of the form `name pattern => e` is `(name (=> pattern e))`. Clause names
are not checked by the reader. The clause block is opened by any row that
contains `extern` (so `pub extern ...` works too); rows inside it cannot open
further blocks.

### Expressions and control

| Source | Tree |
| --- | --- |
| `with rng := key 42, device := gpu: body` | `(with (bindings (:= rng (key 42)) (:= device gpu)) body)` |
| `when c:` block `else:` block | `(when c body else-body)`, each body shaped like any block |
| `when c:` block, no `else` | `(when c body)` |
| `when a: ... else when b: ... else: ...` | `(when a x (when b y z))` |
| `defer close f` | `(defer (close f))` |
| `by induction n; simp` | `(by (induction n) simp)` |
| `by` followed by an indented block, one or more tactics per row | `(by t1 t2 ...)` |
| `loop max:=k state: body` | `(loop (:= max k) state body)` (body is the last item) |
| `match partial s:` with arms | `(partial (match s (=> P1 e1) ...))` |
| `[1 2; 3 4;; 5 6; 7 8]` | `(array (mat (row 1 2) (row 3 4)) (mat (row 5 6) (row 7 8)))` |
| `cast f64 x` | `(cast f64 x)` |
| `cast [n] f32 x` | `(cast (arr (shape n) f32) x)` |
| `'(~name : Model := e)` | `(quote (:= (: (unquote name) Model) e))` |
| `'()` | `(quote (tuple))` |
| `if c then` block, `else` (at the indentation of the row where the `if` statement starts) block | `(if c a b)`, each branch shaped like any block |
| `x.1` | `(. x 1)` |
| `{pos := p, vel := v}` | `(brace (:= pos p) (:= vel v))` |
| `{a b: nat}` | `(brace (: (names a b) nat))` |

### Reader decisions that go beyond the tier 1 tables

- A statement is read as a definition when, outside brackets and before any of
  `fn if then else match with where do by loop when deriving`, its line has a
  `:`, a spaced `:=` (a space on at least one side) or one of `+= -= *= /=`.
  Otherwise it is an expression. A statement whose expression is followed by
  an unspaced `:=` (`x:=1`, `p.x:=1`) is an error.
- `a b: T` on its own is `(: (names a b) T)`. With a body, `f x : T := e` is a
  function with a result type: `(:= (: (f x) T) e)`.
- A `where` after a result type holds requirements; any other `where` holds
  one binding. `f x where Num t := e`, with no result type, is therefore read
  as an expression with a local binding of `Num t`:
  `(where (f x) (:= (Num t) e))`. A `where` holds one binding, and a line
  ending in `where` does not open a block. Several `where` after one
  expression are siblings in one node, `(where e b1 b2 ...)`, whether they
  are on one row or on continuation rows: the value of a `where` binding
  never takes a further `where`, also when that value ends in an inline
  `fn`, `if`, `do` or other body
  (`e where a := fn x: y where b := 1` is
  `(where e (:= a (fn (params x) y)) (:= b 1))`). Brackets and indented
  blocks start afresh: a `where` inside `( )`, `[ ]`, `{ }`, `'( )`, an
  indented block, a `match` arm row or a `by` tactic row belongs to the
  expression there (`e where a := (b where b := 1) where c := 2` is
  `(where e (:= a (where b (:= b 1))) (:= c 2))`).
- Parentheses and braces read their items the same way: `x: T` is `(: x T)`,
  `a b: T` is `(: (names a b) T)`, `x := v` is `(:= x v)` and `a b: T := d` is
  `(:= (: (names a b) T) d)`, in every position.
- A hole in a pattern or a parameter list is not counted as a hole. In a type
  position, parentheses that own a hole are written as `(paren e)` like
  anywhere else (elaborator round 4), so a theorem statement may use
  `(_ * 2)`; a bare `_` in a type outside parentheses is left alone.
  Quote parentheses are a boundary but are never written as `paren`.
- `..` directly before `]`, `,` or `)` has `()` as its upper bound; `..` with
  no lower bound is read only at the start of an index or shape entry.
- In a type position a bracket group is an array type when the token after its
  `]` can start an operand (a name, a literal, `(`, `[`, `{`, `'`, `~`, `~@`
  or `record`). The elements of an array literal are read as expressions, also
  inside a type position.
- The first argument of `cast` is a single operand: `cast [n] f32 x` keeps
  `x` as the second argument, so the array type there takes only the next
  operand (with its fields and indices) as its element type.
- In an array literal, every binary operator other than `-` continues the
  element whatever its spacing (`[a +b]` is `(array (+ a b))`).
- `(a,)` is an error (a trailing comma outside braces and parameter lists), so
  there is no one-element tuple. The parameter lists that allow a trailing
  comma are those of definition heads, `fn`, `extern` heads, `macro` heads and
  union alternatives. `use m (a, b,)`, index lists, shapes and `with`
  bindings do not.
- Layout: a line ending in `:`, `:=`, `do`, `by`, `then`, `else` or `=>`, or
  an `extern` head, opens an indented block. A line ending in `where` or
  anything else does not ("unexpected indentation"). A match arm `P =>`
  followed by an indented block is `(=> P body)`, also in a one-line
  `match s: P =>`. Only a match arm takes a block after `=>`: an `extern`
  clause `name pattern =>` followed by a deeper row is an "unexpected
  indentation" error, and a deeper row after any other line ending in `=>`
  is an error too.
- A continuation row produces no layout token, whatever its indentation: it
  joins the last row read, even when that row is inside a deeper block. So a
  `where` or `|>` row at the indentation of a definition, after an indented
  body, continues the last row of the body, and a `deriving` row after an
  indented `trait` or `impl` body attaches to that body's last row.
- Strings read the escapes `\\ \" \n \t \r \0`; characters also `\'`. Any
  other escape (`\'` in a string, `\x`, `\q`, ...) is an error.
- Nesting is limited: 500 levels of brackets or blocks, 2000 levels of
  expression. Deeper input is an error, not a crash.
