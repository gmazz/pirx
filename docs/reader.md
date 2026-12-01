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
| `"a\nb"` | string | printed with quotes; escapes `\\ \" \n \t` |
| `'a'` | character | printed as `'a'` |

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
| `{H: 1.0, C: 2.0}` | `(brace (: H 1.0) (: C 2.0))` |
| `{n:=5}` | `(brace (:= n 5))` |
| `(a + b) * c` | `(* (+ a b) c)` |
| `(a, b)` | `(tuple a b)` |
| `()` | `(tuple)` |
| `(_ * 2)` | `(paren (* _ 2))` |
| `if c then a else b` | `(if c a b)` |
| `fn x: x * 2` | `(fn (params x) (* x 2))` |
| `fn i j: i < j` | `(fn (params i j) (< i j))` |
| `fn (x: A): b` | `(fn (params (: x A)) b)` |
| `'(a + b)` | `(quote (+ a b))` |
| `~x` | `(unquote x)` |
| `~@xs` | `(unquote-splice xs)` |
| `e where x := v` | `(where e (:= x v))` |

Rules:

- Precedence and associativity are the operator table of spec section 3.
  Application binds tighter than every operator; `.` and `[ ]` bind tighter
  than application.
- Spacing (spec section 2): brackets touching the expression before them index
  it; brackets after a space start an array literal. A `-` with an operand on
  its left is subtraction unless it has a space before it and none after, in
  which case it is negation and starts a new argument or element. A `-` with no
  operand on its left is negation.
- `:=` with no space on either side is a named argument. Any other `:=` binds.
- Parentheses are dropped. They are kept as `(paren e)` only when `e` contains
  a `_` that is not inside a deeper boundary (inner parentheses, index brackets,
  or the right operand of `|>` or `|@`). A tuple is never wrapped in `paren`.
- A hole in index brackets or in a pipeline stage stays a bare `_`.

### Types

A type is read in type position only: after `:` in a signature or binding, on
either side of `->`, on the right of `type` and `distinct`, in a `where`
requirement, and as the first argument of `cast`.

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

Layout (spec section 2): a line ending in `:`, `:=` or `do` opens an indented
block; inside parentheses, brackets and braces newlines are free; a line that
begins with a binary operator other than `-` continues the previous line. Tabs
in indentation are an error.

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

<!-- Tier 2 table goes here -->
