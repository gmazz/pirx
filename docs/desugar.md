# Desugar contract (M1, steps 5a and 5b)

Desugaring is a tree-to-tree pass that runs after the reader (and, from M4,
after macro expansion). It does two things that need no types and no name
lookup:

1. **Holes** become explicit functions (spec section 3, "Holes").
2. **Definitions** are put in one normal form, with light signatures completed
   as far as syntax allows (spec section 6): grouped parameters are split and
   bare parameters take their type from a `var` declaration.

It does not resolve names, decide whether `x := e` in a block is a new binding
or a rebinding, bind implicit sizes, or touch `|>`, `if`, `do`, `with`, `?`.
Those belong to later passes.

## Interface

```lean
Pirx.desugar (trees : Array Tree) : Except DesugarError (Array Tree)
```

Input: the reader's trees for one file, in order. Output: one tree per input
tree, in order. `pirx desugar FILE` reads the file, desugars and prints each
tree on its own line, or prints `FILE:LINE:COL: error: MESSAGE` and exits 1.
New nodes carry the position of the node they replace.

## 1. Holes

A hole is the symbol `_` in expression position. Each hole belongs to its
smallest enclosing boundary. The boundaries, as they appear in reader trees:

| Boundary | Reader tree | After desugaring |
| --- | --- | --- |
| parentheses | `(paren e)` | `(fn (params _1 ... _k) e')` |
| index brackets | `(index a i ...)` with a hole among the index arguments | `(fn (params _1 ... _k) (index a i' ...))` |
| pipeline stage | the right operand `s` of `(\|> l s)` or `(\|@ l s)` | `(\|> l (fn (params _1 ... _k) s'))` |

`e'` is `e` with its own holes replaced by symbols `_1`, `_2`, ... Holes are
numbered in source order across an outermost boundary and everything nested in
it, and each boundary lists only the holes it owns. Numbering restarts at `_1`
for the next outermost boundary. So a generated name never shadows another:
`(_[_])` is `(fn (params _1) (fn (params _2) (index _1 _2)))`.

Rules:

- The reader emits `(paren e)` only when the parentheses own a hole, so every
  `paren` node becomes a function and no `paren` node remains in the output.
- The head of a pipeline (the leftmost operand of a `|>`/`|@` chain) is not a
  stage. A hole there belongs to an enclosing boundary.
- A hole in the indexed expression itself (`a` in `(index a i)`) is not inside
  the index brackets; it belongs to an enclosing boundary.
- A hole with no enclosing boundary is an error: "hole outside parentheses,
  index brackets or a pipeline stage".
- These `_` are not holes and are left alone: in a pattern (the left operand of
  a match arm `(=> P e)`), in a parameter list (`(params ...)`, a definition
  head), on the left side of `:=`, `+=`, `-=`, `*=`, `/=` (so `(_, atoms) := e`
  keeps its wildcard), and a bare `_` inside a type (the second operand of
  `(: x T)`, the first operand of `cast`). A `(paren e)` inside a type is a
  boundary like any other and becomes a function (elaborator round 4).
- Nothing inside `(quote ...)`, `(macro ...)`, `(extern ...)`, `(trait ...)` or
  `(by ...)` is changed by this pass; a `paren` node there stays. Everywhere
  else no `paren` node remains.
- `if`, `match` and blocks are not boundaries: a hole in an `if` condition or a
  `match` subject needs enclosing parentheses like any other.
- A parameter's default value is an expression with no enclosing boundary.

| Source | After desugaring |
| --- | --- |
| `y := (_ * 2)` | body `(fn (params _1) (* _1 2))` |
| `y := (_ < _)` | body `(fn (params _1 _2) (< _1 _2))` |
| `y := a[_, j]` | body `(fn (params _1) (index a _1 j))` |
| `y := x \|> pow _ 2` | body `(\|> x (fn (params _1) (pow _1 2)))` |
| `y := (_ \|> f \|> g)` | body `(fn (params _1) (\|> (\|> _1 f) g))` |
| `y := map (f _) xs` | body `(map (fn (params _1) (f _1)) xs)` |
| `y := (_, x)` | body `(fn (params _1) (tuple _1 x))` |
| `y := (f _ (g _))` | body `(fn (params _1) (f _1 (fn (params _2) (g _2))))` |
| `y := (f (g _) _)` | body `(fn (params _2) (f (fn (params _1) (g _1)) _2))` |
| `y := a[_ + 1]` | body `(fn (params _1) (index a (+ _1 1)))` |
| `y := (a[_] + 1)` | body `(+ (fn (params _1) (index a _1)) 1)` |
| `y := a \|@ (_ < _) \|> sum` | body `(\|> (\|@ a (fn (params _1 _2) (< _1 _2))) sum)` |
| `y := _ + 1` | error |

## 2. Definitions

### Where a `:=` is a definition

- at top level, including inside the branches of a top-level `when`;
- inside an `impl` body;
- inside `let`, and in the bindings of `where`;
- in a block, when its head is a function head `(name p ...)` (a local function).

Everything else in a block is left as the reader wrote it, with holes resolved:
`(:= x e)`, `(:= (: x T) e)`, `(:= (. p f) e)`, `(:= (index a i) e)`,
`(:= (tuple a b) e)`, and the `+=` family. A later pass decides whether those
bind or rebind.

Also left unchanged, in every context: a `:=` whose head is a tuple, and a `:=`
whose head name is capitalized (`Atom := record {...}`, `Meters := distinct f32`).

The wrappers `(pub D)`, `(partial D)`, `(# ann D)` and `(deriving D ...)` are
kept, and `D` is desugared inside them.

### Normal form

```
(def NAME (params P ...) (result T) (requires R ...) BODY)
```

- `NAME` is the head's name.
- `(params ...)` lists the parameters in order; it is empty for a constant.
- `(result T)` holds the stated result type, or `()` when none is stated.
- `(requires ...)` holds the trait requirements, empty when none.
- `BODY` is the desugared body.

An element definition (indices after the head) keeps the same outer form, and
its body is

```
(elements (indices I ...) ELEMTYPE BODY)
```

where `ELEMTYPE` is the type stated after the indices, or `()`. In that case the
outer `(result ...)` is `()`.

### Parameters

| In the head | In `(params ...)` |
| --- | --- |
| `(: a T)` | `(: a T)` |
| `(: (names a b) T)` | `(: a T) (: b T)` |
| `(:= (: dt f32) 0.002)` | `(:= (: dt f32) 0.002)` |
| `(:= (: (names eps sigma) f32) 1)` | `(:= (: eps f32) 1) (:= (: sigma f32) 1)` |
| `(brace ...)` (implicit parameters) | unchanged |
| bare `x`, with `var x: T` earlier in the file | `(: x T)` |
| bare `(:= x d)`, with `var x: T` earlier | `(:= (: x T) d)` |
| bare `x` or bare `(:= x d)`, no `var` for it | error: "parameter `x` has no type; give it one or declare `var x: T`" |

- A `var` applies to the definitions after it in the file; a later `var` for
  the same name replaces it from there on. `(var (: (names a b) T))` declares
  both names. `var` forms stay in the output unchanged.
- `var` also applies to local function definitions in blocks, and to function
  definitions bound by `let` and `where`.
- An explicit parameter type always wins over a `var`.
- Grouped names inside `(brace ...)` are not split.
- A top-level `when` branch with several rows keeps its `(block ...)` wrapper,
  and each `:=` row in it is a definition.
- Inside an `impl` body, bare parameters are left bare and are never an error:
  their types come from the trait.
- In `(fn (params ...) e)`, grouped names are split the same way; bare
  parameters stay bare (lambda parameter types are inferred).

### Examples

Given `var x: [n] f32` earlier in the file:

| Source | After desugaring |
| --- | --- |
| `tol : f64 := 1e-9` | `(def tol (params) (result f64) (requires) 1e-9)` |
| `spread := max - min` | `(def spread (params) (result ()) (requires) (- max min))` |
| `dot (a b: [n] f32) := sum (a * b)` | `(def dot (params (: a (arr (shape n) f32)) (: b (arr (shape n) f32))) (result ()) (requires) (sum (* a b)))` |
| `center x := x - sum x / n` | `(def center (params (: x (arr (shape n) f32))) (result ()) (requires) (- x (/ (sum x) n)))` |
| `lj (r: f32, eps sigma: f32 := 1) := 4 * eps` | `(def lj (params (: r f32) (:= (: eps f32) 1) (:= (: sigma f32) 1)) (result ()) (requires) (* 4 eps))` |
| `sum (x: [n] t) : t where Num t, Ord t := fold add zero x` | `(def sum (params (: x (arr (shape n) t))) (result t) (requires (Num t) (Ord t)) (fold add zero x))` |
| `zeros {n: nat} : [n] f32 := fill 0` | `(def zeros (params (brace (: n nat))) (result (arr (shape n) f32)) (requires) (fill 0))` |
| `transpose (a: [m, n] t) [i, j] := a[j, i]` | `(def transpose (params (: a (arr (shape m n) t))) (result ()) (requires) (elements (indices i j) () (index a j i)))` |
| `matmul (a: [m, k] f32, b: [k, n] f32) [i, j] : f32 := dot a[i] b[_, j]` | `(def matmul (params (: a (arr (shape m k) f32)) (: b (arr (shape k n) f32))) (result ()) (requires) (elements (indices i j) f32 (dot (index a i) (fn (params _1) (index b _1 j)))))` |
| `c[i: Fin n] := x[i]` | `(def c (params) (result ()) (requires) (elements (indices (: i (Fin n))) () (index x i)))` |
| `g := fn (p q: f32, r): p` | `(def g (params) (result ()) (requires) (fn (params (: p f32) (: q f32) r) p))` |
| `pub partial loopy x := loopy x` | `(pub (partial (def loopy (params (: x (arr (shape n) f32))) (result ()) (requires) (loopy x))))` |
| `let e := exp x` (in a block) | `(let (def e (params) (result ()) (requires) (exp x)))` |
| `let d[i] := e[i+1] - e[i]` (in a block) | `(let (def d (params) (result ()) (requires) (elements (indices i) () (- (index e (+ i 1)) (index e i)))))` |
| `e / sum e where s := 1` | `(where (/ e (sum e)) (def s (params) (result ()) (requires) 1))` |
| `w := x \|> pow _ 2` (in a block) | `(:= w (\|> x (fn (params _1) (pow _1 2))))` |
| `z: f32 := 1` (in a block) | `(:= (: z f32) 1)` |
| `atoms.vel += dt * f` (in a block) | `(+= (. atoms vel) (* dt f))` |
| `impl Num f32:` with member `neg y := 0 - y` | `(impl (Num f32) (def neg (params y) (result ()) (requires) (- 0 y)))` |
| `Atom := record { pos: [3] f32 }` | unchanged |
| `f y := y` with no `var y` | error |

## Not changed by this pass

`var`, `use`, `require`, `type`, `trait`, `extern`, `macro`, `(quote ...)`,
`(by ...)`, type declarations with a capitalized head, and every expression form
other than the hole boundaries above (they are walked for holes and for nested
definitions, and otherwise copied).
