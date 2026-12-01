# Pirx: Language Specification (Draft 0.2)

Dec 1, 2026 · @Gio

*Named after Pilot Pirx, a character created by the Polish writer Stanisław Lem.*

## 1. Overview

Pirx is a compact, readable, dependently typed array language for high-performance computing that is also general purpose. Array code compiles to StableHLO and runs on CPUs, GPUs and TPUs through OpenXLA. Everything else compiles to C.

**Design goals**

- **Compact but readable:** APL-level density from rank polymorphism, pipelines, element definitions and light signatures, not from glyphs. Source is plain ASCII.
- **Very consistent:** one tree format, one definition form, one meaning per operator, a fixed operator table.
- **Dependently typed:** shapes, sizes and index sets live in types. Shape errors are compile errors.
- **Homoiconic:** every piece of syntax maps to one uniform tree that programs can quote, inspect and generate, and every definition keeps its tree.
- **Functional:** pure by default, with effects in types. Functions are values that compose with `|>` and combine with arithmetic.
- **Portable performance:** one program runs on Mac and Linux CPUs, Apple and Linux GPUs, server GPUs and TPUs, with no CUDA in user code.
- **Small and extensible:** a small core (13 special forms and 4 array primitives) plus packages, in the spirit of Scheme and C.
- **Data-oriented:** structure-of-arrays layout by default, enum-indexed arrays, plain values.
- **Honest about trust:** every definition carries a trust level, from proved down to trusted, and foreign code never raises it.

**The unifying idea.** An array is a function over a finite index set. `a[i]` is function application, and `c[i] := e` defines an array by its elements, just as `f x := e` defines a function. This one idea gives compact notation, a minimal set of primitives, and a semantics that can be reasoned about in proofs.

**Scope of this draft.** Section 14 lists the kernel's forms; its typing and equality rules follow Lean 4's and are not yet written out here. Everything else is described at the level needed to start implementation. Open decisions are collected in section 21.

## 2. Lexical structure

Source files are UTF-8, but every token outside string literals and comments is ASCII. File extension: `.px`, with `.pirx` accepted as the long form.

- **Identifiers:** letters, digits and `_`, starting with a letter. User-defined types, constructors and traits are capitalized. Values, functions, built-in scalar types (`f32`, `nat`) and type variables (`t`) are lowercase. Names may contain `.` only as module qualification (`md.lj`).
- **Keywords:** `type`, `record`, `distinct`, `trait`, `impl`, `deriving`, `macro`, `intro`, `extern`, `use`, `pub`, `partial`, `require`, `var`, `fn`, `let`, `where`, `if`, `then`, `else`, `match`, `by`, `do`, `when`, `with`, `defer`, `loop`, `and`, `or`, `not`, `cast`.
- **Numeric literals are untyped:** `3`, `0.5`, `1e-6`, `0x1F`. A literal takes the type its context requires (section 9). Underscores may separate digits: `1_000_000`.
- **Other literals:** strings `"..."` with `\` escapes, characters `'a'`, booleans `true` and `false`. A quote always starts with `'(`, so it never clashes with a character.
- **Comments:** `--` to end of line; `{- ... -}` nested block comments.
- **Annotations:** `#name`, with optional arguments, on the line before a definition: `#lower stablehlo.dot_general`, `#layout aos`, `#shapes static`, `#keep_tree`.
- **Layout:** a line ending in `:`, `:=` or `do` opens an indented block. The block ends when indentation returns. Inside parentheses, brackets and braces, newlines are free. A line that begins with a binary operator continues the previous line, so a pipeline can put one `|>` stage on each row; `-` is the exception, because it can also be negation. Tabs are not allowed for indentation.
- **Spacing** matters in two places. Brackets that touch the expression before them index it (`x[i]`); brackets after a space start an array literal (`f [1 2 3]`). A `-` with an operand on its left is subtraction, as in `f - x`, `a-b` and `[x - 1]`, unless it has a space before it and none after: `f -x` passes `-x`, and `[x -1]` has two elements. A `-` with no operand on its left is always negation, as in `(-x)`, `a * -b` and `x[..-1]`.

## 3. Syntax and the uniform tree

Every construct is a head applied to arguments, and every construct reads into the same tree type. This is what makes the language homoiconic without Lisp brackets.

**Operators.** The operator table is fixed. Macros cannot add operators or change precedence. Each operator has exactly one meaning; overloading happens through traits (section 10), never through the parser.

| Level (high to low) | Operators | Associativity | Meaning |
| --- | --- | --- | --- |
| 1 | `.` `[ ]` | left | field, index |
| 2 | application | left | call |
| 3 | `?` | postfix | error propagation |
| 4 | `^` | right | power |
| 5 | unary `-`, `not` | prefix | negation |
| 6 | `*` `/` `%` `@` | left | multiply, divide, remainder, matrix product |
| 7 | `+` `-` | left | add, subtract |
| 8 | `..` | none | range: `0..n` is the numbers from 0 up to, not including, `n` |
| 9 | `=` `==` `!=` `<` `<=` `>` `>=` | none | equality proposition, comparison |
| 10 | `and` | left | logical and |
| 11 | `or` | left | logical or |
| 12 | `\|>` `\|@` | left | pipe: `x \|> f` is `f x`, and a function on the left composes; `a \|@ p` keeps the elements of `a` whose position satisfies `p` |

Calls bind tighter than every operator, and field access and indexing bind tighter than calls. So `norm atoms.vel` is `norm (atoms.vel)`, `f x + 1` is `(f x) + 1`, and in `read_pdb "file" ?` the `?` applies to the whole call.

Punctuation is not in the table, and a few marks have more than one role, told apart by position. `:=` binds a name: in a definition, a `let`, a default, a named argument or a rebinding. `:` gives a type after a name, opens a body after a head such as `fn x` or `match s`, and pairs a key with a value inside braces. `.` reaches into a record, a module or a small vector. `_` is a hole in an expression and a wildcard in a pattern. The rest have one role each: `->` builds function types, `=>` separates match arms, `,` separates, `+=` `-=` `*=` `/=` rebind a name with an operator, `'(` quotes, `~` unquotes, `|` separates union alternatives and `#` starts an annotation.

**Application** is juxtaposition: `f x y` applies `f` to the argument list `(x, y)`. Named arguments use `name:=value`: `step atoms dt:=0.001`.

**Holes.** A `_` in an expression turns the smallest enclosing parentheses, index brackets or pipeline stage into a function of its holes, taken left to right. A stage is what follows a `|>` or `|@`; the head of a pipeline is not a stage. So `(_ * 2)` is `fn x: x * 2`, `(_ < _)` is `fn i j: i < j`, `a[_, j]` is `fn i: a[i, j]`, and in `x |> pow _ 2` the stage is `fn y: pow y 2`. In `(_ |> f |> g)` the hole sits at the head, so it belongs to the parentheses and the whole pipeline is one function. A hole never reaches past its boundary: in `map (f _) xs` only `f _` becomes a function.

**The tree.** A node is either an atom (symbol, number, string) or a list `(head arg ...)`. The reader maps surface syntax to trees mechanically:

| Surface | Tree |
| --- | --- |
| `a + b * c` | `(+ a (* b c))` |
| `f x y` | `(f x y)` |
| `f x := e` | `(:= (f x) e)` |
| `x \|> f a` | `(\|> x (f a))` |
| `a \|@ p` | `(\|@ a p)` |
| `a[i, j]` | `(index a i j)` |
| `a[_, j]` | `(index a _ j)` |
| `x[1..n]` | `(index x (.. 1 n))` |
| `c[i, j] := e` | `(:= (index c i j) e)` |
| `x: [n, 3] f32` | `(: x (arr (shape n 3) f32))` |
| `a b: [n] f32` | `(: (names a b) (arr (shape n) f32))` |
| `var x: [n] f32` | `(var (: x (arr (shape n) f32)))` |
| `p.vel` | `(. p vel)` |
| `p.vel += e` | `(+= (. p vel) e)` |

Types, patterns and declarations are trees too, so macros can generate them.

**Type positions.** The reader takes `[n] f32` as a type, not as a literal applied to `f32`, wherever a type is expected: after `:` in a signature or binding, on either side of `->`, on the right of `type` and `distinct`, in a `where` requirement and as the first argument of `cast`. How an array type is written in any other expression position is an open question (section 21).

**Quote and unquote.** `'(expr)` produces the tree of `expr` without evaluating it. `~x` inside a quote splices in the value of `x`. `~@xs` splices a list of trees. Trees carry source positions and hygiene marks (section 12).

**Functions as data.** Every definition keeps its tree. At compile time, `tree.of f` returns the tree of the definition `f`, after macro expansion, with every parameter type written out. This works for every definition in the build, because packages ship as source (section 18); for an `extern` it returns the tree of its `reference`. A macro or compile-time function can read a function, transform it and splice the result back as a new definition. At run time a function is compiled code, unless it carries the annotation `#keep_tree`: its tree then ships with the binary, and host code can read it with `tree.of` and run a transformed version through the interpreter.

## 4. Types

Types are ordinary values that can be computed and passed around. In practice most dependency is in shapes, and shape checking is automatic.

**Element types:** `bool`, `i8` `i16` `i32` `i64`, `u8` `u16` `u32` `u64`, `f16` `bf16` `f32` `f64`, `Real` (the target's default float, section 9), `nat` (arbitrary precision, host only), `char`, `str`.

**Index sets.** Any type with a finite, known number of values can index an array. Built-in index sets:

- `Fin n`: the numbers `0 .. n-1`. Writing `[n]` in a shape means `Fin n`.
- `Range lo hi`: the numbers from `lo` up to, but not including, `hi`, with `lo` never negative. Writing `[lo..hi]` in a shape means `Range lo hi`, and `Fin n` is `Range 0 n`.
- Enums: `type Element := H | C | N | O` is an index set of size 4.
- `bool`, and products of index sets: `[n, 3]` is indexed by `Fin n` paired with `Fin 3`.

**Array types.** `[s1, s2, ...] t` is an array indexed by `s1, s2, ...` with elements of type `t`. Examples: `[n] f32`, `[n, 3] f64`, `[Element] f32`, `[Element, 3] f32`.

**Bounded sizes.** `[<= cap] t` holds at most `cap` elements. It is short for a length `k`, known only at run time, together with an array `[k] t` stored in `cap` slots, so storage stays fixed and bounded arrays compile to StableHLO. Each selection (section 5) introduces a new `k`. Mapping a function over a bounded array keeps its `k`, so two arrays that come from the same selection still combine elementwise. Two bounded arrays with different lengths do not: `a + b` is then a compile error, and the code must first bring them to one length, for example with `zip`, which keeps the shorter. A bound on an inner axis, as in the `[K, <= n] t` that `group` returns, stands for one length per row.

**Sizes known at run time.** A function can return an array whose size is not known until it runs, as a dependent pair: `read_pdb (path: str) : IO (Result Error (n: nat, [n] Atom))`. Binding the result opens the pair. `(n, atoms) := read_pdb path ?` names the size, and `atoms` then has type `[n] Atom`. `atoms := read_pdb path ?` leaves the size unnamed: the array still has one fixed size that the compiler tracks, but no name chosen by the library enters the caller's scope.

**Records:** `record { pos: [3] f32, vel: [3] f32 }`. Fields may have defaults: `record { eps: f32 := 1, sigma: f32 := 1 }`. A record value is written with braces, `{pos: p, vel: v}`, and fields that have defaults may be left out.

**Unions and enums** share one construct. `type Shape := Circle (r: f32) | Rect (w: f32, h: f32)` is a tagged union; an enum is a union whose alternatives carry no payload. Unions may be parameterized: `type Result e a := Ok a | Err e`.

**Distinct types:** `Meters := distinct f32` is a new type with the representation of `f32` and zero runtime cost. No implicit conversion exists in either direction.

**Function types** are dependent: `(n: nat) -> [n] f32` is a function whose result type mentions its argument. `[n] f32 -> f32` is shorthand when no name is needed.

**Universes.** `Type` is the type of types. Universe levels exist to keep the system sound and are always inferred. A library author can write one explicitly, as `Type u`, when inference is not enough; ordinary code never needs to.

**Propositions.** `a = b` is the type of proofs that `a` and `b` are equal, as in Lean. Propositions live in `Prop`: any two proofs of the same proposition are equal, and proofs are erased before code generation. A definition whose type is a proposition is a theorem, and its body is the proof. `==` is different: it computes a `bool`.

A proof is written in one of two ways. A short one is an ordinary term, such as `refl` or a call to another theorem. A longer one starts with `by` and lists tactics, separated by `;` or one per row:

```
rev_rev (x: [n] t) : rev (rev x) = x :=
  by induction n; simp
```

Tactics are compile-time functions over the proof state, written with the tree API (section 12), so libraries can add their own.

**Inference rules**

1. Parameters always have a declared type: written in the signature, or taken from a `var` declaration (section 6). Result types are required on `pub` and recursive definitions and inferred elsewhere. Local bindings, lambdas, index variables and implicit sizes are inferred.
2. A lowercase name that appears unbound in a shape position becomes an implicit size parameter. In `dot (a: [n] f32, b: [n] f32) : f32`, `n` is implicit and inferred at each call. The same holds in a type position: in `transpose (a: [m, n] t)`, `t` is an implicit element type. A mistyped size name therefore becomes a new parameter without an error, so the compiler warns when a size is named only once in a signature that also has other sizes, and the language server marks every auto-bound name.
3. Shape arithmetic is limited to linear expressions over sizes (`n + 1`, `2 * n`, `n - k` with `k <= n` proved). These constraints are decided automatically, so users never write proofs about shapes.
4. Anything beyond rule 3 (for example `n * m` from two variables) is allowed but requires an explicit proof or a runtime check.

## 5. Arrays

An array `[s] t` means a function from the index set `s` to `t`. Four primitives build and consume arrays; everything else is library code.

| Primitive | Form | Meaning |
| --- | --- | --- |
| tabulate | `tabulate f` | the array whose element at `(i, j)` is `f i j`; index ranges come from the types |
| index | `a[i, j]` | element at `(i, j)`; fewer indices give a sub-array (`a[i]` is row `i`) |
| fold | `fold op init x` | combine the elements of `x` with `op`, left to right, starting from `init` |
| loop | `loop max:=k state: body` | iterate `body` until it signals done or `k` steps pass |

`loop` always has a maximum step count, so every program terminates and remains provable. A loop with no bound is available only in host code, marked `partial`.

`fold` has one meaning: left to right. The compiler may regroup it for parallel execution only when `op` has a proved `Assoc` implementation, as integer `+`, `min`, `max`, `and` and `or` do. Float `+` and `*` are not associative, so regrouping them is a `rounded` lowering (section 14): on by default on devices, and off when `deterministic` is set.

**Array literals.** Elements in a row are separated by spaces, and rows by `;`. So `[1 2 3]` has type `[3]` and `[1 2; 3 4]` has type `[2, 2]`; a rank-3 literal separates its matrices with `;;`, as in Julia. A space separates elements, so a call needs parentheses: `[(f x) (g y)]`. An array indexed by an enum is written with keys in braces, each key exactly once: `{H: 1.008, C: 12.011, N: 14.007, O: 15.999}`. The spacing rule of section 2 tells a literal from indexing.

**Element definitions.** Programs rarely call `tabulate` directly. An array is defined by its elements, with the indices written on the left, just as a function is defined by its value at its arguments: `c[i, j] := e` is the array whose element at `(i, j)` is `e`. Index names are new in each definition, and their ranges come from how they are used. The same form works after a function head, in `let` and in `where`.

```
transpose (a: [m, n] t) [i, j] := a[j, i]

outer (f: (s, u) -> v, x: [m] s, y: [n] u) [i, j] :=
  f x[i] y[j]

matmul (a: [m, k] f32, b: [k, n] f32) [i, j] :=
  sum (a[i] * b[_, j])
```

Index names appear only here, on the left of `:=`. The right side uses whole-array functions, and most code needs no indices at all: arithmetic, reductions and pipelines work on whole arrays. The element form is for building blocks that have no named function yet. An index may state its set, as in `[i: Fin n]`, when its use does not determine it. A stated result type follows the indices and gives the element type: `matmul (a: [m, k] f32, b: [k, n] f32) [i, j] : f32 := ...`.

**Shifted indices.** When the right side uses an index with a constant shift, the index set shrinks to the positions, from 0 up, where every access is in bounds, and the index keeps its meaning. `s[i] := x[i-1] + x[i] + x[i+1]` has type `[1..n-1] t`, so `s[i]` is always the body at `i`. `d[i] := x[i+1] - x[i]` and `y[i] := x[i+1]` both have type `[0..n-1] t`, which is `[n-1] t`; the lower bound never goes below 0. An offset array is stored like any other, and `rebase s` renumbers it from 0. Shifts are linear, so the shape rules of section 4 decide them automatically.

**Selecting and grouping.** Three tools do the work of APL's compress and key. Each returns a bounded array, and each is an ordinary pipeline stage.

- `filter p x` keeps the elements whose value satisfies `p`: `x |> filter (_ > 0)`.
- `a |@ p` keeps the elements whose position satisfies `p`, as a flat list. It works at any rank: the test takes one index for each leading axis it looks at, and the remaining axes are kept whole. So `x |@ (_ < 3)` is the first three items of any array, `a |@ (_ < _)` is the part of a matrix above the diagonal, and `c |@ (fn i j k: i < j and j < k)` selects single cells of a rank-3 array. A test with more indices than the array has axes is a compile error. `|@` sits at the same level as `|>` and composes the same way when a function is on its left. It is the operator form of the library function `filter_at`.
- `group k x` puts the elements into one group per key. The keys `k` must have an index-set type `K`, and the result has type `[K, <= n] t`: one bounded row per key, each with its own length. So `m |> group kind |> map sum` is the total of `m` for each kind.

A reduction that follows one of these never builds the intermediate array: `filter` and `|@` lower to `select` against the reducer's identity, and `group` lowers to a segment reduction. Dropped elements are still computed on the device, but they are masked out of both the value and the gradient (section 13).

To keep the shape instead, `mask p fill a` replaces the cells whose position fails `p` with `fill`: `a |> mask (_ < _) 0` is the upper triangle of a matrix, still `[n, n]`.

To get the positions themselves, `where_at p a` returns the positions that pass `p`, as a bounded array of index tuples: `a |> where_at (_ < _)` has type `[<= n * n] (Fin n, Fin n)`. A position test may also read the array, so a neighbor list is `d |> where_at (fn i j: i < j and d[i, j] < rc)`.

**Caps.** A bound of `n * n` is too large for a neighbor list. `capped k x` shrinks any bounded array to at most `k` slots. It returns a record with `items`, of type `[<= k] t`, and `overflow`, a `bool` that is true when `x` held more than `k` elements: `d |> where_at p |> capped 64`. The stages fuse, so the large intermediate array is never built. The host turns the flag into an error or a retry with a larger cap.

**Rank polymorphism.** A function defined on shape `s` applies to any array of shape `[p..., s]` by mapping over the leading axes `p`. Scalars broadcast against arrays. So `a * b + 1` works for scalars, vectors and matrices, and `norm2` defined on `[3] f32` applies to `[n, 3] f32` to give `[n] f32`. Lifting only adds leading axes, which keeps it predictable.

**Frame and cell.** A call is first checked with no lifting, so a shape name such as `[n]` matches the first axis and an element type variable takes the rest. `sum a` on `[n, m] f32` therefore adds the rows and returns `[m] f32`. The compiler lifts only when the whole argument does not fit, over the fewest leading axes that make it fit. `map f a` applies `f` to each item, so `map sum a` gives the row sums. This is the leading-axis rule of J and BQN, and it keeps structure-of-arrays coherent: `(rev atoms).pos` equals `rev atoms.pos`. When two arguments have different frames, the shorter frame must be a prefix of the longer, and its cells repeat along the remaining axes: `mass[atoms.kind] * atoms.vel` scales each velocity by its atom's mass.

Two consequences need care.

- **Which axis a reducer takes.** A reducer written with an element type variable, like `sum (x: [n] t)`, reduces the first axis of a matrix. One written with a fixed scalar type, like `total (x: [n] f32)`, lifts instead and reduces the last. `core` writes every reducer with a type variable, so they all agree.
- **A reduced array does not line up with its source again.** For `a: [n, m]`, `a - sum a` is a shape error. For a square matrix it type-checks and pairs the sums with the wrong axis. Write `map (_ - sum a) a`. The compiler warns when an operator combines an array with a first-axis reduction of itself that is still an array. A reduction down to a scalar, as in `x - sum x / n` on a vector, is fine and gives no warning.

**Indexing forms**

- Index arrays gather: `mass[atoms.kind]` looks up one mass per atom.
- Axis holes: `a[_, j]` is column `j`, the array `c` with `c[i] := a[i, j]`. `_` is the hole of section 3; an array is a function, and this is its partial application.
- Slices: `x[lo..hi]` is the elements from `lo` up to, but not including, `hi`, of type `[hi - lo] t`. Either bound may be left out, and a negative bound counts from the end: `x[..-1]` is `x[..n-1]`, and `x[-3..]` is the last three elements. A single index is never negative. Bounds follow the shape rules of section 4, so `x[1..] - x[..-1]` has type `[n-1] t`, and a slice that could run past the end is a compile error. A slice is renumbered from 0, unlike a shifted element definition, which keeps its offsets.
- Ranges: outside brackets, `lo..hi` is an array of the numbers from `lo` up to, but not including, `hi`, of type `[hi - lo] t`, where `t` is whatever number type the context needs. So `0..n |> map (_ ^ 2)` is the first `n` squares. Inside brackets the same form is a slice.
- Swizzles on axes of size 2 to 4: `v.x`, `v.xy`, `v.zyx` are index 0, indices 0 and 1, and so on (`x y z w`).
- Out-of-range indices are impossible by type: an index has type `Fin n`, `Range lo hi` or an enum. In host code, converting an arbitrary integer to an index returns a `Result` or needs a proof. Device code cannot use `Result`, so it uses the total conversions `clamp_index` and `wrap_index`, which always return a valid index; cell lists and histograms are built with them.

**Structure-of-arrays layout.** An array of records is stored as a record of arrays, recursively. For `atoms: [n] Atom` with `Atom := record { pos: [3] f32, vel: [3] f32, kind: Element }`, `atoms.vel` is a `[n, 3] f32` array with no copying, and on the device each field is its own tensor. `atoms[i]` still reads as a record. The annotation `#layout aos` forces array-of-structures storage where needed (for example to match a C library). Arrays of unions with payloads are stored as a tag array plus one payload array per alternative, and a `match` over them lowers to `select` on the device. The first release keeps them out of device code; a later release allows them.

## 6. Definitions and functions

There is one definition form. A top-level definition names a function, lists typed parameters and gives a result type:

```
step (atoms: [n] Atom, dt: f32 := 0.002) : [n] Atom :=
  ...
```

A definition without parameters is a constant: `tol : f64 := 1e-9`. A constant defined from literals alone, with no stated type, stays untyped like a literal and takes the type each use needs: `pi := 3.141592653589793` works with `f32` and `f64` alike.

**Light signatures.** The full form above is always allowed, and three abbreviations shorten it. Parameter types are written out before type checking, so `tree.of` always shows them in full; an inferred result type is filled in by the elaborator and shown on hover.

- **Grouped parameters:** names that share a type are listed together, as in `dot (a b: [n] f32)`. A group can share a default: `(eps sigma: f32 := 1)`.
- **Inferred results:** a private definition that is not recursive may leave out its result type. `pub` definitions always state it.
- **`var` declarations:** `var atoms: [n] Atom` gives a name a type for the rest of the file, as `variable` does in Lean. A parameter written without a type takes it from there, and a definition whose parameters are all bare names needs no parentheses. A bare parameter with no `var` in scope is a compile error; parameter types are never guessed from use. `var` is private to its file, and `pub` definitions spell their types out.

```
var atoms: [n] Atom

dot (a b: [n] f32) := sum (a * b)
kinetic atoms := sum (0.5 * mass[atoms.kind] * norm2 atoms.vel)
step (atoms, dt: f32 := 0.002) := ...
```

**`fn` vs definitions.** `fn x: x * 2` is an anonymous function, an expression usable anywhere. A definition is shorthand for binding a name to an `fn` at module level, with one extra power: it may refer to itself. Recursion is checked for termination (structural, or by a decreasing measure); otherwise the definition must be marked `partial`, which keeps it out of proofs and out of device code.

**Argument lists, not currying.** A function takes all its arguments at once. This keeps named and default arguments simple and error messages clear.

- Positional: `step atoms 0.001`
- Named: `step atoms dt:=0.001`. Named arguments may appear in any order after the positional ones.
- Defaults may refer to earlier parameters: `solve (a: [n, n] f64, tol: f64 := 1e-9 * n)`.
- Partial application uses a hole (section 3): `map (step _ dt:=0.001) batches`, and `(_ * 2)` is `fn x: x * 2`.

**Implicit parameters** are written in braces when they cannot be auto-bound: `zeros {n: nat} : [n] f32`. Callers usually leave them out; `zeros {n:=5}` supplies one explicitly.

**Pipelines and composition.** `|>` feeds what is on its left into the function on its right. It is the one operator for both applying and composing.

- **A value on the left:** `x |> f` is `f x`.
- **A function on the left:** `g |> f` applies, giving `f g`, only when the parameter of `f` that receives it has a function type, as in `loss |> grad`. With any other parameter type it composes, giving `fn x: f (g x)`. That includes a type variable with a trait requirement, so `sqrt`, which needs `Float t`, and `(_ ^ 2)` are ordinary stages. An array type `[s] t` does not count as a function type here. So `center |> diff |> sum` is a function, and `x |> center |> diff |> sum` is a value.
- **The one rejected case:** piping a function into a parameter whose type is a type variable with no trait requirement is a compile error, because it could mean either. The message offers the two clear forms: `Some g` to apply, and `(_ |> g |> Some)` to compose.
- **What the rule reads:** only the two elaborated signatures, with inferred requirements filled in. It never searches for trait implementations, so adding an `impl` cannot change what a pipeline means. If editing a private stage's body drops an inferred requirement, its callers get the error above instead of a silent change.
- **Extra arguments:** the piped value becomes the last positional argument, so `xs |> map sqrt` is `map sqrt xs` and `atoms |> step dt:=0.001` is `step atoms dt:=0.001`. A hole overrides this: `x |> pow _ 2`.
- **Rows:** a line that begins with `|>` continues the previous line (section 2), so a pipeline can put one stage on each row.

```
roughness :=
  center
  |> diff
  |> (_ ^ 2)
  |> sum
```

Composition happens only through `|>`; in a plain call a missing argument is still an arity error.

**Function arithmetic.** Operators lift over functions as they lift over arrays, because an array is a function over its index set. For `f` and `g` with the same parameters, `f - g` is `fn x: f x - g x`, so `spread := max - min`. A number next to a function acts as a constant function, as in APL trains, so `sum / 2` is `fn x: sum x / 2`. The cost is that a forgotten argument can still type-check: `max - min x` is the function `fn y: max y - min x`, and the error appears only where a number was expected. When the operands are known at compile time, the result is inlined and stays device-eligible.

**Visibility.** Definitions are private to their module unless marked `pub`.

## 7. Expressions and control

Everything is an expression; blocks evaluate to their last line.

- **`let` and `where`:** `let e := exp (x - max x)` inside a block, or `e / sum e where e := exp (x - max x)` after an expression.
- **`if`:** `if c then a else b`. Both branches are required and must have the same type. On arrays, `if` lifts elementwise like any other function (it lowers to `select`). Both branches are then computed, and the one not chosen is masked out of the value and the gradient (section 13).
- **`match`:** exhaustive pattern matching over unions, records, literals and tuples. A non-exhaustive match is a compile error unless written `match partial`.

```
area (s: Shape) : f32 :=
  match s:
    Circle r => pi * r^2
    Rect w h => w * h
```

- **`do`:** sequences effectful steps in host code (section 11). `x := e` inside `do` binds a result.
- **`when`:** compile-time branching on the build target (section 15). All branches are type-checked; only the active one is compiled and linked. Its branches do not open a scope, so a name bound in every branch is visible after it.

```
when target.has tpu:
  batch := 128
else:
  batch := 32
```

- **`with`:** sets fields of the implicit context for a block (section 11): `with rng := key 42, device := gpu: run_sim p`. A `with` block is an expression with its own scope, so bind its value to use it afterwards: `out := with rng := key 42: run_sim p`.
- **`defer`:** in host code, runs a cleanup action when the enclosing block exits by any path, including `?` returns: `f := open path ?` then `defer close f`. Not allowed in device code.
- **Rebinding:** inside a block, an assignment to a path on a name that is already bound rebinds that name. `atoms.pos := p` means `let atoms := update atoms pos:=p`, and `+=`, `-=`, `*=` and `/=` combine with the old value: `atoms.vel += dt * f`, `hist[k] += 1`. Values stay immutable; when the old value is not used again, in-place reuse (section 16) makes it a real in-place update. With an index array on the left the statement is a scatter, and `+=` adds up repeated indices. A new name with indices, as in `let c[i] := e`, is an element definition (section 5), not a rebinding.

## 8. Errors as values

There are no exceptions. A function that can fail returns `Result e a`, and failure is handled or passed on explicitly.

- **Propagation:** `x ?` returns early from the enclosing function with the error if `x` is `Err`, and otherwise unwraps the value. The enclosing function must itself return a `Result` with a compatible error type. `main` may have the type `IO ()` or `IO (Result e ())`; with the second, an `Err` prints the error and exits with status 1.
- **Conversion between error types** goes through the trait `From e1 e2`, so `?` can lift a file error into an application error without boilerplate.
- **Handling:** `match` on `Ok` and `Err`, or the library functions `or_else default x` and `expect "message" x` (the latter aborts with the message, host only). Both read well as pipeline stages: `x |> or_else 0`.
- **Optional values** use `type Option a := Some a | None` with the same `?` operator.

**Device code cannot fail.** A function whose type mentions `Result` or `Option` is not device-eligible. Numerical problems on the device are reported as data: NaN propagation, explicit flag arrays (for example a neighbor-list overflow flag), or a `check` clause evaluated after the kernel returns. The host then turns these into `Result` values.

**Aborts** (`panic`) exist for broken invariants only. They are host-only and are never used for expected failures.

## 9. Numerics

No numeric conversion is ever implicit. Literals are untyped, so this rule costs almost nothing in practice.

- **Untyped literals:** `0.5 * x` with `x: [n] f32` makes `0.5` an `f32`. A literal that does not fit its type (for example `300` as `u8`, or `0.1` as an integer) is a compile error.
- **Defaults:** an unconstrained integer literal is `i64`; an unconstrained float literal is `Real`. `Real` is fixed for a whole build by its target (section 15): `f32` when the build targets a GPU or TPU, `f64` when it targets CPUs only. It never changes at run time. Despite its name, `Real` is a floating-point type, not the mathematical real numbers.
- **Conversion:** `cast f64 x` converts explicitly, elementwise on arrays. Narrowing casts (`f64` to `f32`, `i64` to `i32`) are allowed but marked by the formatter.
- **Mixed operands** are a type error: `x_f32 + y_f64` does not compile.
- **Floating point** follows IEEE 754 for the chosen type. The compiler may fuse operations and regroup float reductions on the device (a `rounded` lowering, section 14) unless determinism is requested.
- **Determinism:** the context field `deterministic` (default `false`) forces a fixed reduction order and deterministic scatter-add, at some cost in speed.
- **Precision per target:** `f64` on a target without fast `f64` (TPUs) is a compile-time warning, and an error under the policy `require fast_f64`. On a target with no `f64` at all (Apple GPUs) it is always an error. Code written with `Real` triggers neither.
- **Integer overflow:** fixed-width integer arithmetic wraps, in every build and in proofs. `checked_add`, `checked_mul` and their relatives return an `Option` for code that must detect overflow. `nat` never overflows.

**Sizes and indices are untyped too.** An implicit size or an index used as a number takes the type its context requires, like a literal: any float type, or `i64`. So `sum x / n` and the test `a |@ (fn i j: i % 2 == 0)` need no cast. Other integer types need `cast`.

## 10. Overloading

Overloading uses traits, which work like type classes in Lean and traits in Rust. A trait is a record of operations; an implementation is a value of that record that the compiler fills in automatically. No new core feature is needed.

```
trait Num a:
  add : (a, a) -> a
  mul : (a, a) -> a
  zero : a

impl Num f32:
  add := prim.add_f32
  mul := prim.mul_f32
  zero := 0
```

Operators are trait operations: `+` is `Num.add`, `@` is `MatMul.matmul`, `==` is `Eq.eq`.

| Operators | Trait |
| --- | --- |
| `+` `-` `*` and unary `-` | `Num` |
| `/` `%` | `Float` for floats, `Integral` for whole numbers |
| `^` | `Num` with a whole-number exponent, `Float` otherwise |
| `@` | `MatMul` |
| `==` `!=` | `Eq` |
| `<` `<=` `>` `>=` | `Ord` |

`and`, `or` and `not` work on `bool` only and lift over arrays like any other function. `|>`, `|@`, `=`, `:=`, `.`, `[ ]` and `?` have fixed meanings and cannot be given new ones.

Implementations lift pointwise: where `Num t` exists, so do `Num ([s] t)` and `Num (d -> t)`, the second within the limits of section 6.

**Requirements.** A signature states the traits its types need in a `where` clause before `:=`:

```
sum (x: [n] t) : t where Num t :=
  fold add zero x
```

Several requirements are separated by commas: `where Num t, Ord t`. `pub` definitions state them; private ones may leave them out and have them inferred, like their result types. This `where` sits in the signature, before `:=`, so it never clashes with the `where` that names local values after a body.

**Coherence rules** keep resolution predictable:

1. At most one implementation can match any type. Overlapping implementations are an error.
2. An implementation must be defined in the package that owns the trait or the type. Orphan implementations are rejected.
3. Implementation search has a fixed depth limit and never backtracks across packages.

**Standard traits:** `Eq`, `Ord`, `Num`, `Float`, `Integral`, `Show`, `Hash`, `Index` (finite index sets: `Fin n`, `Range lo hi`, enums, products, `bool`), `Assoc` (operations proved associative), `MatMul`, `From` (error conversion), `Diff` (differentiable types, section 13).

Traits can be derived for records and unions: `type Element := H | C | N | O deriving Eq, Ord, Show, Index`.

## 11. Effects and context

Functions are pure unless their type says otherwise. Three effects exist, and the compiler infers them.

| Effect | Meaning | Host | Device |
| --- | --- | --- | --- |
| `IO` | files, network, printing, clocks, foreign calls not declared pure | yes | no |
| `Rand` | draws random numbers from the context key | yes | yes |
| `Ctx` | reads fields of the implicit context | yes | yes |

An effect appears in a function's type, for example `sample (n: nat) : Rand [n] f32` or `main : IO ()`. Effectful steps are sequenced with `do`.

**The implicit context** is a typed record available to every function that asks for it, in the spirit of Odin's `context`:

| Field | Type | Default |
| --- | --- | --- |
| `rng` | `Key` | seeded from the clock in `main`, fixed in tests |
| `device` | `Device` | the fastest device the build targets (`cpu`, `gpu`, `tpu`) |
| `mesh` | `Mesh` | a single device, no sharding |
| `deterministic` | `bool` | `false` |
| `checkpoint` | `Policy` | store every loop state |
| `log` | `Logger` | standard error |

`with` overrides fields for a block: `with rng := key 42, deterministic := true: run_sim p`.

**Several devices.** `with mesh := (x, y): train p batch` runs a block on a grid of devices with axes named `x` and `y`. Types stay unchanged: the compiler splits arrays across the mesh with Shardy's propagation, and the same code runs on one device when no mesh is set.

**Randomness stays pure.** The `Rand` effect is implemented by threading the key: each draw splits the key and passes the rest on, as in JAX, but the compiler does the threading. The generator is Threefry, written in `core` with wrapping addition and the bitwise functions `xor` and `rotl` on unsigned integers, as JAX does. It is ordinary proved code, so the same key gives the same random bits on every device. Pirx does not use `stablehlo.rng_bit_generator`, because the StableHLO specification does not guarantee that its output matches between implementations. Values computed from the bits can still differ between devices by floating-point rounding, and between builds whose `Real` differs.

## 12. Metaprogramming

Macros are functions from trees to trees that run at compile time, before type checking. They create syntax; they do not replace functions.

```
macro unless (c, body) :=
  '(if not ~c then ~body else ())
```

**Rules**

1. **Hygiene:** names introduced by a macro never capture or shadow names at the use site. The expander uses scope sets, as Racket does. A macro can deliberately introduce a visible name with `intro name`.
2. **Thin macros, thick functions:** a macro should translate syntax into calls to ordinary typed functions. Logic belongs in functions, which are type-checked once, compiled once and provable. Libraries should not be written as macros.
3. **Scoped syntax:** a package's syntax extensions apply only in files that say `use pkg.syntax`. The active syntax of any file is visible in its first lines.
4. **No new operators:** macros can define new keyword forms (`model:`, `forcefield:`), never new operator symbols or precedence.

**Compile-time execution.** Macros and type-level computation run in the compiler's interpreter, with access to the tree API (`tree.head`, `tree.args`, `tree.pos`, `tree.of`), to files inside the package's own directory for embedding (`embed "params.dat"`) and to nothing else. Compile-time code cannot read other files or use the network.

**Typical uses:** domain-specific blocks, `deriving` clauses, generating `extern` bindings from C headers, embedding data files, and optimizer rewrite rules that come with a proof (`rewrite exp (log x) => x proof exp_log`).

## 13. Automatic differentiation

Differentiation is a core transformation on kernel terms, so it works on any pure function built from primitives, including library code.

- `grad f` for `f : X -> t`, where `t` is any float type, returns `X -> X`, the gradient. `X` can be any type with the trait `Diff`: floats, arrays of floats, records and tuples of them.
- `jvp f x v` gives forward mode (directional derivative); `vjp f x` gives reverse mode and returns the pullback.
- `value_and_grad f` returns both, which most optimizers and HMC need.
- **Through control flow:** `if` and `match` differentiate per branch. `fold` differentiates exactly. `loop` differentiates by storing states; the context field `checkpoint` trades memory for recomputation.
- **Masked elements:** an element left out by a selection, by `mask` or by an array `if`, and every unused slot of a bounded array, contributes nothing to a gradient, even where computing it gives an infinity or NaN, as `lj` does at distance 0 and `log` does at 0. Reverse mode guarantees this with one rule: a zero cotangent always yields a zero contribution. In code that feeds a mask, the compiler guards with a `select` every primitive whose partial derivative reads a computed value. That includes `*`, whose partial is the other operand, as well as `/`, `sqrt`, `log`, `^` and `norm`. Custom rules must obey the same rule: a `grad_rule` or an `extern` `grad` clause returns zero for a zero cotangent, and test mode checks it.
- **Custom rules:** a definition can supply its own derivative with `grad_rule`, used for numerical stability (for example `logsumexp`) and required for `extern` functions (section 17). A foreign function without a rule cannot be differentiated; the compiler reports an error instead of producing wrong gradients.
- **Non-differentiable points** follow documented conventions (for example the gradient of `abs` at 0 is 0, and of `norm` at the zero vector is 0).

Derivatives of primitives are proved correct against their reference definitions over the real numbers. Floating-point evaluation of a function and of its derivative is trusted in the same way (section 14), so `grad` keeps a function's trust level; it does not raise it.

## 14. Core calculus (kernel)

The kernel is the small, trusted checker that every program is reduced to before code generation. Everything in sections 2 to 13 is translated (elaborated) into these terms. The design follows Lean 4's kernel, including its typing rules, its definitional equality and its proof-irrelevant `Prop`. This draft lists the forms and leaves the rules to be written out (section 21).

**Term forms (7 plus literals)**

| Form | Written | Meaning |
| --- | --- | --- |
| Variable | `x` | a bound or global name |
| Application | `f a` | function call |
| Abstraction | `fn (x: A): b` | function value |
| Dependent function type | `(x: A) -> B` | type of functions whose result type may mention `x` |
| Let | `let x: A := v; b` | local definition, visible to type checking |
| Universe | `Type u`, `Prop` | type of types at level `u`, and the type of propositions |
| Inductive type | `type ... := ...` | declares a type, its constructors, and its generated eliminator |
| Literals | `42`, `"text"` | machine numbers and strings with built-in fast arithmetic |

Records, unions, enums, `Fin n`, `Option`, `Result`, equality and the logical connectives are all inductive types declared in the standard library. `match` and recursion compile to eliminators or to well-founded recursion. The kernel knows nothing about them specifically.

**Surface layers.** The surface language reaches the kernel in three steps.

- **Special forms (13):** definition, `var`, `fn`, `let`, `match`, `type`/`record`/`distinct`, `trait`/`impl`, quote and unquote, `macro`, `grad`, `extern`, `use`, `by`. The modifiers `pub` and `partial` attach to definitions.
- **Elaborator forms:** these need types, so the elaborator expands them during type checking: `|>` and `|@`, element definitions, slices and ranges, holes, rebinding, array `if`, `?`, `do`, `with` and `when`. They are not macros, because macros run before types are known.
- **Macros:** purely syntactic rewrites that run before type checking, such as `defer`, `deriving` and user macros.

Light signatures are completed before and during elaboration, so none of this reaches the kernel.

**Array primitives (4):** `tabulate`, index, `fold`, `loop`. Each is a kernel constant with a **reference definition** in terms of functions over index sets (for example, an array of shape `[n] t` is defined as `Fin n -> t`). Proofs use the reference definitions. The compiler never executes them; it lowers each primitive to StableHLO or C.

**Other primitives:** the `extern` boundary (section 17). Machine arithmetic on numeric types is built in, with reference definitions where they exist (integers) and axioms where they cannot (floating point). Random numbers need no primitive, because the generator is library code (section 11).

**Lowering rules.** Library functions can be tagged to compile to a specific fast operation, for example `#lower stablehlo.dot_general` on `matmul`. Each rule is either **proved** (the fast operation equals the reference definition; possible for exact operations like transpose, gather and integer arithmetic) or **rounded** (floating-point operations whose fast form regroups arithmetic, like float `sum`, `dot` and `fft`; the result equals the reference over the real numbers and differs only by rounding). This mirrors Lean's natural numbers, which are defined inductively but computed with the GMP library.

**Axioms:** function extensionality, propositional extensionality, quotient types, and the floating-point axioms. `pirx trust` lists every axiom a program depends on.

## 15. Compilation model

One front end checks every program. The splitter then sends general-purpose code to C and array kernels to StableHLO, so users never write or see either.

&#91;embedded content: compilation pipeline · 5 front-end stages, 2 back ends\]

The splitter is the key step: it decides per function, from types, where code can run, and per call where it should.

**Build target.** `target` names what a build is for and is fixed at compile time: `pirx build --target cpu,gpu`. `when` tests it, and it decides `Real` (section 9). The context field `device` then picks, at run time, among the devices the build targets.

**Device eligibility.** A function can run on a device when all of the following hold. The compiler infers this; when a function the user expects to be eligible is not, the error names the reason.

- It has no `IO` effect and does not return `Result` or `Option`.
- It uses only numbers, booleans, enums, fixed-size records and arrays of them.
- Every higher-order argument can be resolved and inlined at compile time.
- Recursion is structural on a compile-time size, or written with `fold` or `loop`.
- It allocates no heap values other than arrays of known or bounded size.

**Where eligible code runs.** Being eligible is not a reason to leave the host. Every eligible function is also compiled to C, and a call runs on a device only when it is reached from code already on the device, or when its arrays are large: by default at least 4,096 elements in total. For a size known only at run time the test is made at run time, on the actual size, so a ten-atom file stays on the host. Small fixed arrays, such as `[3] f32` vectors in host code, never pay for a device dispatch. The annotations `#device` and `#host` on a definition override the choice.

**Host backend.** Kernel terms are lowered to a host IR with explicit reference counting and reuse, then printed as one C file per module with `#line` directives. The driver calls the C compiler and links the runtime library.

**Device backend.** Array code is specialized for the shapes at the call site, fused, and emitted as StableHLO text during development or the versioned portable format for distribution. The program hands it to XLA through PJRT (CPU, NVIDIA, AMD, TPU) or to IREE (Metal, Vulkan, CPU). A kernel whose shapes are known when the program is built is compiled ahead of time and stored in the executable. A kernel whose shapes are known only at run time compiles the first time it is called with a given shape and is cached. This is the only just-in-time compilation in the system, and an executable carries the device compiler only when it contains such kernels.

**Shapes known only at run time.** By default a kernel is compiled once per shape and cached. When a kernel sees many different shapes, the runtime changes strategy. On IREE targets it switches to dynamic shapes, which compile once and run somewhat slower. On XLA targets, which need static shapes, it pads each array up to the next size in a short list of bucket sizes and masks the padding. A function can request a mode with the annotation `#shapes static` or `#shapes dynamic`.

**Interpreter.** A tree-walking interpreter runs the REPL, macros and compile-time code. It is also the reference behavior that tests compare both backends against.

**Driver and caching.** `pirx run` hashes the source, dependencies, compiler version, target and flags. A cache hit runs immediately; a miss emits C, compiles and stores the result. Errors from the C compiler are always reported as internal compiler errors with a saved log, never as user errors.

**C compiler discovery:** the environment variable `PIRX_CC`, then `cc`, `clang` and `gcc`. On a Mac without one, the tool prints one instruction: install Apple's command-line tools. Builds use `-O2` by default, `-O0 -g` in debug mode, and `-march=native` only when requested.

**Reproducible builds.** `pirx build --reproducible` uses a pinned `zig cc`, downloaded once and recorded in the lockfile, so the same source gives the same binary on every machine. Without the flag the system compiler is used. The guarantee covers host code and the kernels compiled ahead of time, whose device compiler version is pinned in the lockfile too. Kernels compiled at run time depend on the machine's drivers and are not covered.

## 16. Runtime and memory

The runtime is a small C library linked into every program. Memory is managed by reference counting with in-place reuse, following Lean.

- **Reference counting:** every heap value carries a count. There is no tracing garbage collector and no collection pauses.
- **In-place reuse:** when an operation consumes a value whose count is 1, it updates that value in place. Pure code such as `set a i v` then costs the same as a mutation. The compiler inserts reuse and avoids count updates it can prove unnecessary.
- **Cycles:** immutable values cannot form cycles, so reference counting is complete. Mutable references (`Ref a`, host only) are the one exception and are documented as such.
- **Arrays:** unboxed, contiguous and aligned to 64 bytes. Arrays of records use structure-of-arrays layout (section 5). Small fixed arrays (up to 4 elements of a scalar type) are passed by value.
- **Device buffers:** arrays on a device are runtime handles owned by the host. The runtime moves data between host and device only when a function on the other side needs it, and frees device memory when the handle's count reaches 0.
- **Strings:** UTF-8, immutable, with byte-offset indexing and character iteration.
- **Threads:** host code can run tasks in parallel with `spawn` and `await` (library). Reference counts are atomic only for values shared between threads.
- **Resources:** files, sockets and plugin handles are released deterministically by `defer` or when their count reaches 0.

## 17. Foreign interface and trust levels

Foreign code is welcome, but its guarantees are never overstated. Every foreign function is declared with a typed `extern` and gets a trust level that spreads to everything that calls it.

```
extern lapack.gesv (a: [n, n] f64, b: [n] f64) : [n] f64
  symbol    "dgesv_"
  layout    col_major
  target    cpu
  pure
  reference solve_ref
  check     x => norm (a @ x - b) <= 1e-8 * norm b
  grad      gesv_vjp
```

**Clauses**

- `symbol`: the C name to link against.
- `layout`: how arrays cross the boundary, `row_major` (the default) or `col_major`. The compiler transposes or copies as needed.
- `target`: backends where the library exists. Calling it on another target is a compile error.
- `pure`: the function has no side effects. Without it, the call has the `IO` effect.
- `reference`: a definition in Pirx with the same type. Proofs are about the reference, and test mode compares the two on random inputs. Required for every `pure` extern that a package publishes (section 18). Bindings with the `IO` effect, such as file formats, have none.
- `check`: a postcondition evaluated on every result at runtime. A failed check returns an error, or aborts in non-`Result` contexts.
- `grad`: a derivative rule. Without it, the function cannot be differentiated.

Shapes declared in an `extern` type are verified at runtime at the boundary, since the foreign code cannot be checked.

**Calling convention.** An array crosses the boundary as a pointer to contiguous storage plus one size per axis; scalars and small fixed arrays go by value. Outputs written through pointer arguments, results that overwrite an input, and integer status codes such as LAPACK's `info` are handled by a small C shim that the binding package supplies. A declarative form for these is an open question (section 21).

**Custom device kernels.** Code that does not fit StableHLO well, such as sparse updates or hand-tuned kernels, is written outside Pirx and declared as an `extern` that becomes an XLA custom call. It gets a trust level like any other foreign call, and a `reference` in Pirx keeps it testable on every target.

**Trust levels**

| Level | Applies to | Guarantee |
| --- | --- | --- |
| `proved` | code built only from the kernel and proved lowering rules | properties proved in Pirx hold exactly |
| `rounded` | code that uses a rounded lowering rule (float `sum`, `dot`, `fft`) | properties hold over the real numbers; results differ only by floating-point rounding |
| `checked` | foreign calls with a `check` clause | each result satisfies the checker, which is itself Pirx code |
| `imported` | StableHLO imported from other frameworks | type and shape at the boundary; fusable, differentiable and portable, but unproven |
| `trusted` | foreign calls without a `check` | behavior assumed from documentation |

The table runs from the strongest level to the weakest. A function's level is the weakest level of anything it calls. `pirx trust main` prints every foreign assumption and axiom a program relies on.

**Policies.** A module or project can require a minimum level: `require checked` accepts `proved`, `rounded` and `checked` code, and makes any `imported` or `trusted` call there a compile error.

**Why foreign code cannot be proved:** it is distributed as machine code without a formal model; floating-point results depend on operation order, CPU features and thread count; GPU drivers and shader compilers are closed and change between versions; dynamic linking can load any version; and most specifications are informal prose. A short checker written in Pirx often recovers a proved guarantee anyway.

## 18. Modules and packages

The language stays small by moving everything possible into packages, and packages stay reliable through hash-locked, reproducible builds.

**Modules.** One file is one module. `use md.forces` imports public names; `use md.forces (lj, coulomb)` imports selected names; `use md.forces as f` qualifies them. Syntax extensions require the explicit form `use md.syntax` (section 12).

**Manifest.** Each package has a `package.px` file that defines one record, in ordinary Pirx syntax:

```
package := {
  name: "md-tools",
  version: "0.3.0",
  needs: ["core >= 1.0" "chemfiles-bind >= 0.4"],
  targets: [cpu gpu tpu],
  trust: checked,
}
```

`trust` declares the weakest level inside the package; the tool verifies it.

**Versions.** Semantic versioning with minimal version selection, as in Go: the build uses the oldest version that satisfies every requirement. Resolution needs no solver and always gives the same answer.

**Lockfile.** `package.lock` records the content hash of every dependency. The same lockfile gives the same build on every machine.

**Sources.** Packages are fetched from git URLs plus a hash. A central index can be added later without changing the format.

**Collections.** `core` is the standard library, shipped with the compiler. Its names are in scope in every file without an import. `vendor` holds curated, maintained bindings to widely used native libraries (BLAS and LAPACK, FFTW and PocketFFT, VkFFT, HDF5, chemfiles, DLPack).

**Pure fallback rule.** A package that publishes a `pure` `extern` must include its `reference` implementation in Pirx. When the native library is missing on a machine, the program still runs, more slowly, and the tool says so. Bindings with the `IO` effect have no reference and simply need their library.

**Trust in the tool.** `pkg add` shows a package's trust level before installing. Projects can set `require proved` or `require checked`, and packages below the bar are rejected.

**Distribution format.** Packages are distributed as source plus typed core IR. The IR allows specialization and fusion across package boundaries. Native code and StableHLO are compiled on the user's machine and cached.

## 19. Toolchain and standard library

One binary, `pirx`, contains the compiler, interpreter, package manager and language server.

| Command | Does |
| --- | --- |
| `pirx run file.px` | compile if needed (cached), then run |
| `pirx build file.px` | produce a standalone executable |
| `pirx repl` | interactive session, using the interpreter |
| `pirx test` | run tests, including reference-vs-extern comparisons |
| `pirx trust main` | list every foreign assumption and axiom |
| `pirx fmt` | format source in the one canonical style |
| `pirx pkg add / update / lock` | manage dependencies |
| `pirx lsp` | language server: types and shapes on hover, errors as you type |

**Standard library (`core`) outline**

- **Prelude:** `Option`, `Result`, `Error`, `or_else`, `expect`, `List`, `Map`, `Set`, strings, standard traits, `compose`.
- **Arrays:** `tabulate`, `map`, `zip`, `sum`, `prod`, `max`, `min`, `any`, `all`, `count`, `scan`, `transpose`, `reshape`, `concat`, `rev`, `rebase`, `slice`, `gather`, `scatter`, `sort`, `top_k`, `filter`, `filter_at` and `group` (bounded results), `where_at` (positions), `capped`, `mask`, `clamp_index`, `wrap_index`, `outer`, `matmul`, `fft`.
- **Math:** elementary functions, checked integer arithmetic (`checked_add` and relatives), bitwise functions on integers (`xor`, `bit_and`, `bit_or`, `bit_not`, `shl`, `shr`, `rotl`, `rotr`) with proved lowerings, `linalg` (solve, decompositions, reference implementations), `stats`.
- **Randomness:** `Key`, `split`, `uniform`, `normal`, `categorical`, `permutation`, all built on a Threefry generator written in Pirx.
- **Differentiation:** `grad`, `jvp`, `vjp`, `value_and_grad`, checkpointing.
- **Host:** files, processes, time, tasks, logging, command-line arguments.
- **Interop:** DLPack, StableHLO import and export.
- **Small vectors:** `vec2`, `vec3`, `vec4`, `mat3`, `mat4`, quaternions, swizzles.
- **Units:** dimension-checked quantities built on `distinct` and type-level computation.

**Domain packages (outside `core`):** molecular dynamics (neighbor lists, periodic boundaries, force fields, integrators, thermostats, PME), Bayesian inference (distributions, HMC, NUTS, variational inference, a `model:` syntax), evolutionary computation (mutation, crossover, selection, CMA-ES), energy-based models and active inference.

## 20. Example programs

**Basic array functions**

```
dot (a b: [n] f32) := sum (a * b)

transpose (a: [m, n] t) [i, j] := a[j, i]

matmul (a: [m, k] f32, b: [k, n] f32) [i, j] :=
  dot a[i] b[_, j]

softmax (x: [n] f32) := e / sum e where e := exp (x - max x)

mean (x: [n] t) : t where Float t := sum x / n
```

Calling `dot` on a `[4] f32` and a `[5] f32` is a compile error. `matmul` lowers to one `stablehlo.dot_general`.

**Slices and pipelines**

```
var x: [n] f32

center x := x - sum x / n
diff x := x[1..] - x[..n-1]
positives x := filter (_ > 0) x
spread := max - min
rms := (_ ^ 2) |> mean |> sqrt
col_sums (a: [n, m] f32) := sum a
row_sums (a: [n, m] f32) := map sum a

roughness :=
  center
  |> diff
  |> (_ ^ 2)
  |> sum

upper_sum (a: [n, n] f32) :=
  a
  |@ (_ < _)
  |> sum
```

`diff` has type `[n-1] f32` and `positives` has type `[<= n] f32`. `spread` is `fn x: max x - min x`, and `rms` squares, averages and takes the root. `roughness` is a function built from four smaller ones, written one stage per row; `x |> roughness` applies it. `upper_sum` adds the cells above the diagonal.

**Molecular dynamics fragment**

```
type Element := H | C | N | O deriving Eq, Index

mass : [Element] f32 := {H: 1.008, C: 12.011, N: 14.007, O: 15.999}

Atom := record { pos: [3] f32, vel: [3] f32, kind: Element }

var atoms: [n] Atom

lj (r: f32, eps sigma: f32 := 1) :=
  4 * eps * ((sigma / r)^12 - (sigma / r)^6)

dist (p q: [3] f32) := norm (p - q)

potential atoms :=
  outer dist atoms.pos atoms.pos
  |@ (_ < _)
  |> lj
  |> sum

kinetic atoms := sum (0.5 * mass[atoms.kind] * norm2 atoms.vel)

forces atoms := - grad (fn p: potential (update atoms pos:=p)) atoms.pos

mass_by_kind atoms :=
  mass[atoms.kind]
  |> group atoms.kind
  |> map sum

step (atoms, dt: f32 := 0.002) :=
  atoms.vel += dt * forces atoms / mass[atoms.kind]
  atoms.pos += dt * atoms.vel
  atoms
```

`potential` computes `dist` for every pair, including each atom with itself, where `lj` is infinite. The selection masks those pairs out of both the energy and the forces (section 13). `mass_by_kind` has type `[Element] f32`. In `step`, each `+=` line rebinds `atoms`; the update happens in place when nothing else holds the old value.

**Host program with errors and context**

```
main : IO (Result Error ()) := do
  atoms := read_pdb "protein.pdb" ?
  out := with rng := key 42:
    iterate 1000 (step _ dt:=0.001) atoms
  write_xyz "out.xyz" out ?
  print (cast f64 (kinetic out))
  Ok ()
```

`read_pdb` returns the atoms together with their number, so the size of `atoms` is fixed when the file is read (section 4). The `iterate` loop runs as one compiled device loop; reading and writing files stay on the host.

**Target switch**

```
when target.has tpu:
  batch := 128
else:
  batch := 32
```

**Macro for a domain-specific block (thin macro)**

```
macro model (name, body) :=
  '(~name : Model := log_density (fn params: ~(to_density body)))
```

The macro only rewrites syntax; `log_density` and the samplers are ordinary typed functions.

## 21. Open questions and roadmap

**Open questions**

- [ ] **Kernel rules:** write out the typing, definitional-equality and erasure rules. This draft points to Lean 4's. This includes how a float program is read over the real numbers, which the `rounded` level and the derivative theorems rely on and which is not defined yet.
- [ ] **Types in expression position:** how is an array type such as `[n] f32` written where a value is expected, outside the type positions of section 3?
- [ ] **Foreign calling convention:** a declarative form for output arguments, in-place results and status codes, in place of hand-written C shims (section 17).
- [ ] **Named axes:** the `map` idiom and a compiler warning cover reductions in this draft (section 5). Are named axes wanted later?
- [ ] **Self-hosting:** the compiler stays in Lean for now. Revisit after M7 whether to rewrite it in Pirx.

**Roadmap.** Each milestone produces something usable.

1. **M0, reader:** parse, print the tree, quote and unquote.
2. **M1, type checker and interpreter:** kernel, elaborator, shape solver, frame rule, tree-walking interpreter and REPL. The interpreter is the reference behavior for all later backends.
3. **M2, device backend:** `tabulate`, `fold`, index and `loop` lowered to StableHLO, `filter`, `|@` and `group` lowered to `select` and segment reductions, each lowering rule tagged `proved` or `rounded`, run on IREE (CPU, then Metal and Vulkan). The existing Lean prototype is the seed.
4. **M3, host backend:** C output with reference counting and in-place reuse; `pirx run` and `pirx build` with caching.
5. **M4, macros and packages:** hygienic expander, `tree.of`, `use` scoping, manifest, lockfile, minimal version selection.
6. **M5, numerics:** automatic differentiation with masked gradients, `Rand`, PJRT for NVIDIA GPUs and TPUs, DLPack. The molecular dynamics example of section 20 runs in full from here.
7. **M6, foreign code and tooling:** `extern` with the `checked`, `imported` and `trusted` levels, `vendor` bindings, language server, formatter.
8. **M7, proofs:** `by` tactics, `simp`, and a library of proved array laws.
