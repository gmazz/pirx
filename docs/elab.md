# Elaborator contract, round 1 (M1 step 6)

The elaborator turns the trees of one module, after name resolution
(`docs/resolve.md`), into kernel declarations (`docs/kernel.md`) and has the
kernel check each one. This round covers the core of the language without
traits, arrays, effects and recursion.

Spec sections: 4 (types, inference rules), 6 (definitions), 7 (`let`, `where`,
`if`, `match`), 9 (literals). Where this file and the spec differ, this file
wins for the round and the difference is listed under "Choices to confirm".

## Interface

```lean
Pirx.elab (trees : Array Tree) : Except ElabError (ElabResult × Array Warning)
```

`pirx elab FILE` reads, desugars and resolves FILE, then elaborates it.

| Outcome | Standard error | Exit status |
| --- | --- | --- |
| success | warnings, as `FILE:LINE:COL: warning: MESSAGE` | 0 |
| an error in the program, or a form outside this round | `FILE:LINE:COL: error: MESSAGE` (first error only) | 1 |
| the kernel rejects a declaration the elaborator produced, or any other internal failure | `FILE:LINE:COL: internal error: MESSAGE` | 2 |

Status 2 is always an elaborator bug: a program error must be found by the
elaborator and reported with status 1. Standard output on success is one line
per module-level definition, `NAME : TYPE`, for people to read; its format is
not fixed and tests do not look at it.

A form outside this round gives "not supported yet: WHAT" with status 1.

Code: `Pirx/Elab.lean` and `Pirx/Elab/*.lean`. The elaborator is not trusted.
It must not change the trusted kernel files (`Level`, `Term`, `Env`, `Reduce`,
`DefEq`, `Infer`, `Inductive`).

## `core` for this round

Until `core` is written in Pirx, the elaborator starts from a fixed set of
kernel declarations, kept in `Pirx/Elab/core.pk` (kernel text format, embedded
in the binary, and accepted by `pirx kernel` on its own). How each item is
encoded is the implementer's choice within the approved kernel decisions
(integers over `Fin (2^k)`, floats opaque). What programs can see:

**Types.** `bool`, `i8 i16 i32 i64`, `u8 u16 u32 u64`, `f32`, `f64`, `Real`,
`nat`, `str`, `Type`, `Prop`. Any two of these are different types; in
particular `Real` is not `f64`, and `i64` is not `u64`. `f16`, `bf16` and
`char` are outside this round.

**Unions.** `type Option a := Some a | None` and
`type Result e a := Ok a | Err e`, as if declared in the module.

**Values.** `true`, `false`, `refl`, and these functions, written `prim.NAME`:

| Names | Type | Meaning |
| --- | --- | --- |
| `add_T`, `sub_T`, `mul_T` for `T` in `nat` and the 8 integer types | `(T, T) -> T` | exact on `nat`, with `sub_nat` stopping at 0; wrapping on fixed-width integers |
| `eq_T`, `lt_T`, `le_T` for the same `T` | `(T, T) -> bool` | comparison; signed for `i8` to `i64` |
| `add_T`, `sub_T`, `mul_T`, `div_T` for `T` in `f32`, `f64`, `Real` | `(T, T) -> T` | no computation rule |
| `lt_T`, `eq_T` for the same `T` | `(T, T) -> bool` | no computation rule |

Applied to literals, the `nat` and integer functions compute: the kernel
accepts `prim.add_i64 2 3 = 5`, `prim.sub_u8 0 1 = 255`,
`prim.lt_i8 (-1) 0 = true` and `prim.sub_nat 2 5 = 0` by `refl`. Nothing is
promised when an argument is a variable.

## What a module may contain

| Tree | Meaning | In this round |
| --- | --- | --- |
| `(def NAME (implicit ...) (params ...) (result T) (requires) BODY)` | definition | yes; a non-empty `(requires ...)` and an `(elements ...)` body are not supported |
| `(type NAME ALT ...)`, `(type (NAME p ...) ALT ...)` | union, enum or alias | yes |
| `(:= NAME (record FIELD ...))` | record type | yes |
| `(:= NAME (distinct T))` | distinct type | yes |
| `(:= NAME T)` with a capitalized `NAME` | alias | yes |
| `(pub D)`, `(# ann D)` | wrappers | looked through; `pub` adds the rule below |
| `(var ...)`, `(use core...)` | | ignored |
| everything else (`trait`, `impl`, `extern`, `macro`, `when`, `require`, `deriving`, `partial`, other `use`) | | not supported yet |

Order does not matter. The elaborator sorts declarations by what they use.

- **Recursion.** A definition that uses itself, directly or through others, is
  "not supported yet: recursive definition" (this includes a constant such as
  `x := x`). A type may use itself in its own alternatives
  (`type Tree := Leaf | Node (l: Tree, r: Tree)`); two types that use each
  other, and a type used inside another type's arguments in its own
  declaration (`Node (kids: Option Tree)`), are not supported yet.
- **`pub`.** A `pub` definition must state its result type.

## Types

| Written | Tree | Meaning |
| --- | --- | --- |
| `i64`, `Shape` | symbol | a `core` or declared type |
| `Result Error i64` | `(Result Error i64)` | a union applied to its type parameters, all of them |
| `(a, b)` | `(tuple A B)` | tuple type, two or more components |
| `()` | `(tuple)` | the unit type; its one value is `()` |
| `A -> R` | `(-> A R)` | function of one argument |
| `(A, B) -> R` | `(-> (tuple A B) R)` | function of two arguments (an argument list, not a tuple) |
| `(x: A, y: B) -> R` | `(-> (tuple (: x A) (: y B)) R)` | the same; the names are allowed and ignored |
| `() -> R` | `(-> (tuple) R)` | function of one argument of unit type |
| `a = b` | `(= a b)` | proposition (see "Equality") |
| `Type`, `Prop` | symbol | |

- `(a, b, c)`, `(a, (b, c))` and `((a, b), c)` are three different types.
- `A -> B -> C` is a function that returns a function.
- Array types, `Fin`, `Range`, dependent tuples `(n: nat, T)` and every other
  type form are not supported yet.

### Type declarations

- **Union.** Each alternative is a constructor. A payload is positional
  (`Ok a`) or named (`Circle (r: f32)`, `Rect (w: f32, h: f32)`); one
  alternative does not mix the two. Type parameters (`e`, `a` in
  `Result e a`) are types. An alternative with no payload is a constant.
- **Record.** `Atom := record { pos: f32, kind: Element }`. A field may have a
  default, `eps: f32 := 1`; the default is checked against the field type and
  may use module-level names but not other fields.
- **Distinct.** `Meters := distinct f32` is a new type, different from `f32`
  and from every other distinct type over `f32`.
- **Alias.** `type Pair := (i64, i64)` and `Pair := (i64, i64)` name an
  existing type; the alias and the type are interchangeable everywhere.

## Definitions

`(def NAME (implicit I ...) (params P ...) (result T) (requires) BODY)`.

- **Parameters.** `(: x T)`, `(:= (: x T) DEFAULT)` and
  `(brace (: n T) ...)`. A default is checked against `T` and may use earlier
  parameters.
- **Implicit names.** Each name in `(implicit ...)` is an implicit parameter.
  Its own type is inferred from how the signature uses it: a name used as a
  type is a `Type`. If the signature does not fix it, that is an error.
- **Brace parameters** are implicit parameters with a stated type.
- **Result.** `(result T)` is checked against the body. With `(result ())` the
  type is inferred from the body.
- **Constant.** No parameters. `tol : f64 := 1e-9`.
- **Untyped constant.** A definition or a block binding with no parameters, no
  stated type and a body that is a number, or `-` applied to a number, is
  untyped: every use behaves as if the literal were written there. So with
  `two := 2`, both `prim.add_f32 two 1.5` and `prim.add_i64 two 1` are
  accepted. A `pub` untyped constant is an error (it must state a type).
- **Theorem.** A definition whose result type is a proposition.

## Expressions

### Literals

A number written with a `.` or an exponent is a float literal; any other
number (decimal with optional `_`, or `0x...`) is an integer literal.
`(neg N)` with a number `N` directly inside is the negative literal.

| Literal | May have type |
| --- | --- |
| integer | any integer type whose range holds it; `nat` when not negative; `f32`, `f64`, `Real` |
| float | `f32`, `f64`, `Real` |
| string | `str` |
| `true`, `false` | `bool` |

- `300` as `u8`, `-1` as `u8` or `nat`, `128` as `i8` and `1.0` as `i64` are
  errors. A float literal whose magnitude is above the largest finite value of
  its type is an error.
- A number never has a `distinct` type; use `cast`.
- Two float literals of one type are equal for the kernel exactly when they
  denote the same decimal number (`1.5`, `1.50` and `15e-1`; also `2` and
  `2.0` at a float type).
- **Defaults.** A literal's type comes from its context anywhere in the same
  module-level definition. If the definition does not fix it, an integer
  literal is `i64` and a float literal is `Real`. When an integer literal and
  a float literal must have the same undetermined type
  (`if b then 1 else 2.5`), it is `Real`.

After defaults, anything whose type is still unknown is an error
("cannot infer the type of ..."), for example `fn x: x` on its own.

### Names and calls

- **Call.** `(f a b (:= name v) (brace (:= n v)))`. Positional arguments
  come first and fill the explicit parameters in order. Named arguments fill
  explicit parameters by name, in any order. A parameter left unfilled takes
  its default. Brace arguments fill implicit parameters by name (brace
  parameters and auto-bound ones). Errors: a missing argument with no
  default; too many arguments; an unknown or repeated parameter name; a named
  argument for a parameter already filled by position.
- **No currying.** A function takes its whole argument list at once.
  `f 1 2` on `f : i64 -> i64 -> i64` is an error; `(f 1) 2` is accepted.
- **Implicit arguments** left out are inferred from the argument types and
  the expected type. One that stays unknown is an error.
- **A function name without arguments** is the function as a value. Its type
  lists all its explicit parameters (defaults do not apply), and its implicit
  parameters are inferred from the context: `apply2 prim.add_i64 1 2`.
- **Function values** (parameters, local bindings, `fn` results) take
  positional arguments only.
- **Constructors** are functions. Named payload fields can be given by name
  (`Rect w:=1 h:=2`). The type parameters of the union are implicit:
  `Some 3`, and `None` where the context gives the type.
- `prim.add_i64` is the tree `(. prim add_i64)`.

### Other forms

| Tree | Rule |
| --- | --- |
| `(fn (params P ...) e)` | function of all its parameters; a parameter is `x` or `(: x T)`; a bare one gets its type from the context |
| `(if c a b)` | `c` is a `bool`; `a` and `b` have one type |
| `(and a b)`, `(or a b)`, `(not a)` | on `bool` only |
| `(tuple a b ...)` | tuple value; `(tuple)` is the unit value |
| `(brace (:= f v) ...)` | record value, see below |
| `(. e f)` | field `f` of a record `e` (when `e` is not a namespace) |
| `(cast T e)` | between a distinct type and the type it was made from, in either direction, and nothing else in this round |
| `(= a b)` | proposition; `a` and `b` have one type |
| `refl` | proof of `a = b` when the kernel finds `a` and `b` equal by computation; otherwise an error |
| `(match s ARM ...)` | see "Match" |
| `(block s ... e)` | see "Blocks" |
| `(where e D ...)` | each `D` is a definition as in a `let`, visible in the later ones and in `e` |

Not supported yet: the operators `+ - * / % ^ @ == != < <= > >= ..`, unary
`-` on anything but a number, `|>`, `|@`, `?`, `index`, array literals,
`do`, `with`, `when`, `defer`, `loop`, `by`, `quote`, `(partial (match ...))`.

**Record values.** `{pos := p, kind := H}`. Every field without a default
must be given; an unknown or repeated field is an error. The record type is
the expected type when the context gives one. Otherwise it is the one record
type of the module that has all the given fields and no other field without a
default; none or several is an error.

### Equality

`(= a b)` is the proposition that `a` and `b` are equal; both sides must have
one type, and literals in it follow the default rule. A theorem proved by
`refl` is how tests observe results:

```
double (x: i64) := prim.add_i64 x x
check : double 21 = 42 := refl
```

`refl` is accepted when the two sides are definitionally equal for the kernel
after elaboration. So these must hold by `refl`:

- a call of a definition equals its body with the arguments put in, and a
  `let`, `where` or block binding equals its value;
- `if true then a else b` equals `a`; a `match` on a constructor equals the
  chosen arm with the pattern variables put in;
- `{f := v, ...}.f` equals `v`; for a record variable `p`,
  `{pos := p.pos, kind := p.kind} = p`;
- destructuring a tuple value gives its components;
- `cast T (cast Meters x) = x` for `x: T`;
- the `prim` arithmetic on literals, as listed above.

A `match` or `if` on a variable does not compute; nothing is promised there
beyond a term being equal to itself.

### Match

`(match s (=> P e) ...)`. All arms have one type. Patterns:

| Pattern | Matches |
| --- | --- |
| `_` | anything |
| lowercase name that is not a constructor | anything, and binds it |
| constructor `C`, `(C p ...)` | that alternative; payload patterns are positional, one per field |
| `true`, `false` | are constructors of `bool` |
| `(tuple p ...)` | a tuple, by component |
| `(brace (:= f p) ...)`, `(brace f ...)` | a record; fields not named are ignored |

- Patterns nest to any depth. Arms are tried in order.
- A match that does not cover every value is an error that names a missing
  case.
- An arm that can never be reached gets a warning: "this arm is never
  reached".
- Number and string patterns are not supported yet.
- A constructor with the wrong number of payload patterns, or of another
  type than the subject, is an error.

### Blocks

`(block s ... e)`: the statements are bindings and `e`, the last row, is the
value. A block that ends in a binding is an error.

| Statement | Meaning |
| --- | --- |
| `(:= x e)` | bind `x` |
| `(:= (: x T) e)` | bind `x`, with `e` checked against `T` |
| `(:= (tuple a b ...) e)`, a brace pattern | destructure; `_` skips a component; nested allowed |
| `(let (def ...))`, `(def ...)` | local definition; with parameters it is a local function |

- A later binding of the same name hides the earlier one.
- A local function may not use itself, and its `(implicit ...)` list must be
  empty (a local function is not generic); otherwise "not supported yet".
- Any other statement (rebinding `p.f := e`, `+=`, a bare expression that is
  not last, `var`) is "not supported yet", except that `var` inside a block is
  an error.

## Examples

Accepted:

```
type Shape := Circle (r: f32) | Rect (w: f32, h: f32)
Atom := record { pos: f32, charge: f32 := 0 }
Meters := distinct f32

width (s: Shape) : f32 :=
  match s:
    Circle r => r
    Rect w h => w

swap (p: (a, b)) : (b, a) :=
  (x, y) := p
  (y, x)

pick (c: bool, x: i64, y: i64 := 7) := if c then x else y
t1 : pick true 1 = 1 := refl
t2 : pick false 1 = 7 := refl
t3 : pick false y:=3 x:=1 = 3 := refl
t4 : width (Rect 2 3) = 2 := refl
t5 : swap (1, true) = (true, 1) := refl
a0 : Atom := {pos := 1.5}
t6 : a0.charge = 0 := refl
len : Meters := cast Meters 2.5
t7 : cast f32 len = 2.5 := refl
unwrap (o: Option a, d: a) : a :=
  match o:
    Some x => x
    None => d
t8 : unwrap None 4 = 4 := refl
```

Rejected, each on its own (with the declarations above):

| Program | Why |
| --- | --- |
| `bad : i64 := 1.5` | float literal at an integer type |
| `bad : u8 := 300` | out of range |
| `bad (x: f32) : f64 := x` | `f32` is not `f64` |
| `bad (x: f64) : Real := x` | `Real` is its own type |
| `bad (m: Meters) : f32 := m` | no implicit conversion |
| `bad : pick true 1 = 2 := refl` | not equal |
| `bad := pick true` | missing argument |
| `bad := pick true 1 2 3` | too many arguments |
| `bad (s: Shape) : f32 :=` match with only the `Circle r` arm | not exhaustive |
| `bad (c: bool) := if c then 1 else true` | branches differ |
| `bad := None` | cannot infer the type |
| `bad := fn x: x` | cannot infer the type |
| `bad (p: (i64, i64, i64)) : (i64, (i64, i64)) := p` | different tuple types |
| `pub bad (x: i64) := x` | `pub` without a result type |

## Choices to confirm

Places where the spec is silent or this round narrows it:

1. `Real` is a type of its own during checking, not an alias of `f64` or
   `f32`, so a program cannot depend on which one a build picks.
2. `cast` is the way into and out of a `distinct` type; a literal never has a
   distinct type.
3. An unreachable match arm is a warning, not an error.
4. A record value without an expected type is resolved by its field names.
5. In a function type, a parenthesized list is an argument list; a function
   of one tuple argument needs an alias for the tuple type.
6. The untyped-constant rule also applies to block bindings.
7. A constant that uses itself, at module level or not, is an error (it is
   reported as a recursive definition for now).
8. `var` inside a block is an error.

## Clarifications added after round 1

Readings shared by the implementation and the test corpus, or chosen by one
of them where the contract was silent:

- **Brace arguments.** `f a {k := v}` fills implicit parameters when every key
  names an implicit parameter of `f` (a brace parameter or an auto-bound
  name); otherwise the braces are a record value passed by position.
- **Argument order.** A positional argument after a named one is an error.
  `prim` functions take positional arguments only.
- **`prim` names.** A name after `prim.` that is not in the table is an error.
  The `Real` functions are spelled `prim.add_Real`, and so on.
- **`cast`** moves one layer: with `Mm := distinct Meters`, `cast Meters m` is
  accepted and `cast f32 m` is not.
- **Float `prim` functions** do not compute, so `prim.add_f32 1.5 2.5 = 4.0`
  is not proved by `refl`.
- **Float range.** "Above the largest finite value" compares the decimal
  number written, with no rounding. An integer literal at a float type is
  checked the same way.
- **One type per binding.** A block binding that is not an untyped constant
  has one type; using it at two types is an error.
- **Implicit names in a signature.** A name used only as an argument of a
  type (`: Option a`) is a `Type`. One whose type is fixed only by a literal
  (`h: n = 3`) gets the literal's default, `i64`.
- **Local functions** written as definitions take named arguments and
  defaults like module-level ones.
- **Kernel limits.** When a `refl` or a declaration exceeds the kernel's step
  or depth budget, the error has status 1 ("too large for the kernel").
- **First error.** Type declarations are checked before definitions, and
  definitions in dependency order, so the first error printed is not always
  the first in the file.
- A pattern `refl` is a variable pattern, like any lowercase name that is not
  a constructor.

Not supported yet, found during the round (all status 1):

- a definition used as a type (`p : Prop := ...` then `(h: p)`); a local
  function whose types depend on its parameters; a theorem with parameters
  used as a function value;
- propositions as record or union fields; parameterized records and distinct
  types; a union field that is a function returning the union itself;
- a branch of `match` or `if` does not learn which case it is in (no
  dependent matching);
- a match whose decision tree exceeds about 20,000 nodes.

Encodings in `Pirx/Elab/core.pk` (regenerate with
`scratch/elab-dev/gen_core.py`, which also forces the rebuild; do not edit by
hand): each integer type is a one-field inductive over `Fin (2^N)`; floats
and `str` are axioms and a float literal is `T.lit` applied to a sign, a
mantissa and an exponent in normal form; tuples are one inductive per arity;
user types are inductives with recursor-built projections.
