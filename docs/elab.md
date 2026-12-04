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

# Round 2 contract: recursion, `partial`, number patterns

Everything from round 1 stays valid except the rules replaced here. Spec:
section 4, inference rule 1 (result types on recursive definitions), section 6
("`fn` vs definitions"), section 7 (`match`), and `docs/kernel.md` section 2
(a `partial` definition is an opaque constant whose type has a value).

Replaced round 1 rules: a definition that uses itself is no longer "not
supported yet"; `(partial D)` and number patterns are supported. The round 1
cases `Tests/elab/reject/unsupported_partial.px` and
`Tests/elab/reject/match_number_pattern.px` are now accepted programs.

## Recursive definitions

A module-level definition with parameters may call itself.

- It must state its result type; leaving it out is an error.
- It must pass the structural rule below or be marked `partial`. Otherwise it
  is an error whose message says the definition is not shown to terminate and
  names `partial`.
- Not supported yet: definitions that call each other when one of them is not
  `partial`; a local function that calls itself; recursion on a decreasing
  measure. A constant that uses itself stays an error.

### The structural rule

The definition has a decreasing parameter: an explicit parameter `x` such
that

1. the type of `x` is `nat`, or a union that uses itself in its alternatives
   (with any type arguments);
2. every use of the definition's own name in its body is a call, by the round
   1 call rules, and the argument it gives for `x` is a variable one step
   smaller than `x`.

A variable `y` is one step smaller than `x` when it is bound by the pattern of
an arm of a `match` whose subject is the parameter `x` itself, and either

- that pattern is a constructor pattern and `y` is the variable written
  directly at a field whose type is the union itself, or
- `x` is a `nat` and that pattern is `y + 1`.

The compiler takes the first parameter, in order, for which this holds.

- The call may be anywhere inside the arm: under `if`, blocks, `where`, `fn`,
  other matches, or the arguments of other calls. The other arguments are
  free and may change from call to call.
- Named arguments, defaults and implicit arguments work at a recursive call
  as at any call. The implicit arguments must be the definition's own (the
  element type may not change from call to call).
- A default value may not use the definition itself.

Outside the rule, so status 1 (as "not supported yet" or as the termination
error; tests look at the status only):

- a variable two or more steps smaller: `rest` in `Cons a (Cons b rest)`,
  `k` in `k + 2`, or a variable bound by a second `match` on a smaller
  variable;
- a `match` whose subject is a tuple or any other expression that contains
  `x`, or a later binding with the same name as `x`;
- the definition's own name used as a value (`map f xs` inside `f`);
- an argument for `x` that is not a variable, as in `f (g t)` or `f (f t)`.

### What computes

These hold by `refl`:

- a call whose decreasing argument is a constructor application or a number
  literal equals the body with the parameters put in; the other arguments
  may be variables;
- so, with the definitions of the examples below,
  `length (Cons 1 (Cons 2 Nil)) = 2`, `add 2 3 = 5` and, for a parameter
  `m`, `add m 0 = m`.

A call whose decreasing argument is a variable does not compute:
`add 0 n = n` is not proved by `refl` and must be rejected.

A theorem may be recursive under the same rule. A branch of a `match` still
does not learn which case it is in, so proofs by induction cannot be written
in this round.

## `partial`

`(partial (def ...))`, also inside `pub`. Spec section 6: a `partial`
definition is kept out of proofs.

- It must have at least one parameter and must state its result type.
- Its body is checked like any body. It may call itself in any way, and
  `partial` definitions may call each other.
- For proofs it is opaque, also when it does not call itself: `spin 3 = spin 3`
  holds by `refl`, and no other equation about `spin` does.
- Any definition may call a `partial` one.
- **Its result type must have a value** that the compiler can write down;
  otherwise it is an error. This is what keeps a `partial` definition from
  proving a false statement. With the parameters in scope, a type has a value
  when one of these holds:

  | Type | Value |
  | --- | --- |
  | the type of one of the definition's parameters | that parameter |
  | `bool`, an integer type, `nat`, `f32`, `f64`, `Real`, `str` | `false`, `0`, `""` |
  | `()`, a tuple | each component has a value |
  | a record | each field has a value |
  | a union | some alternative has no field of the union's own type, and each of its fields has a value |
  | a distinct type | the type it was made from has a value |
  | `A -> R`, `(A, B) -> R` | `R` has a value (the arguments count as parameters) |

  Nothing else has a value: not `Type` or `Prop` (also when a parameter has
  that type: a `partial` definition cannot return a type), not a type
  variable without a parameter of that type, and a proposition only when a
  parameter proves it.

`match partial` is still not supported yet.

How it reaches the kernel: an opaque constant of the definition's type whose
value is the value found above, and a second definition that holds the checked
body for the interpreter of a later round. For a definition `NAME` of
module `m` the opaque constant is `m.NAME` and the second definition is
`m.NAME.body` (a theorem when the result type is a proposition).

## Number patterns

In a match pattern, at any depth:

| Pattern | Tree | Subject type | Matches |
| --- | --- | --- | --- |
| integer literal | a number, or `(neg N)` | an integer type or `nat` | that value |
| `p + N` | `(+ p N)` | `nat` only | a value of at least `N`; `p` is bound to the value minus `N` |

In `p + N`, `p` is a variable or `_` and `N` is an integer literal of at least
1.

- A literal pattern must be in the range of the subject type, as a literal
  expression must (`-1` at `u8` or `nat`, `300` at `u8` are errors). A float
  literal is not an integer pattern.
- **Exhaustiveness.** A match on a fixed-width integer needs an arm that
  catches everything (a variable or `_`), whatever values are listed. A match
  on a `nat` is complete when its literals and `+` patterns cover every
  number: `0` with `k + 1`; `0`, `1` with `k + 2`. The error names a missing
  value.
- **Unreachable arms** get the round 1 warning: the same literal twice,
  `j + 1` after `k + 1`, `5` after `k + 3`, any number pattern after a
  catch-all.
- **What computes.** A match on a number literal equals the chosen arm, with
  `p` replaced by its value.
- Errors: a number pattern on a subject of any other type (`bool`, a union,
  a record, a tuple); `p + N` on a fixed-width integer; `p + 0`.
- Not supported yet: number patterns on `f32`, `f64` and `Real`; string
  patterns.

The resolver accepts `(+ p N)` as a pattern from this round on
(`docs/resolve.md`, "Patterns").

## Examples for round 2

Accepted:

```
type List a := Nil | Cons a (List a)

length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => prim.add_nat (length t) 1

append (xs: List a, ys: List a) : List a :=
  match xs:
    Nil => ys
    Cons h t => Cons h (append t ys)

rev_onto (xs: List a, acc: List a) : List a :=
  match xs:
    Nil => acc
    Cons h t => rev_onto t (Cons h acc)

add (m: nat, n: nat) : nat :=
  match n:
    0 => m
    k + 1 => prim.add_nat (add m k) 1

sign (x: i64) : i64 :=
  match x:
    0 => 0
    -1 => 7
    _ => 1

small (n: nat) : bool :=
  match n:
    0 => true
    1 => true
    k + 2 => false

partial spin (x: i64) : i64 := spin x

partial even (n: nat) : bool :=
  match n:
    0 => true
    k + 1 => odd k
partial odd (n: nat) : bool :=
  match n:
    0 => false
    k + 1 => even k

partial first (xs: List (Option a), d: a) : a :=
  match xs:
    Nil => d
    Cons (Some v) t => v
    Cons None t => first t d

t1 : length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : add 2 3 = 5 := refl
t3 (m: nat) : add m 0 = m := refl
t4 : rev_onto (Cons 1 (Cons 2 Nil)) Nil = Cons 2 (Cons 1 Nil) := refl
t5 : sign (-1) = 7 := refl
t6 : small 7 = false := refl
t7 : spin 3 = spin 3 := refl
```

Rejected, each on its own (with the declarations above):

| Program | Why |
| --- | --- |
| `f (x: i64) : i64 := f x` | not shown to terminate |
| `down (n: i64) : i64 := if prim.eq_i64 n 0 then 0 else down (prim.sub_i64 n 1)` | an `i64` does not get structurally smaller; needs `partial` |
| `length2 (xs: List a) :=` with the body of `length` | recursive without a result type |
| `bad (n: nat) : add 0 n = n := refl` | a call on a variable does not compute |
| `bad : spin 3 = 3 := refl` | `partial` is opaque |
| `partial bad (x: nat) : x = 1 := bad x` | the result type has no value the compiler can write |
| `partial bad (xs: List a) : a := bad xs` | the same: no parameter of type `a` |
| `partial bad : i64 := bad` | `partial` needs a parameter |
| `bad (x: i64) : i64 :=` match with arms `0 => 1` and `1 => 2` | no catch-all arm |
| `bad (n: nat) : nat :=` match with arms `0 => 1` and `k + 2 => k` | `1` is missing |
| `bad (x: i64) : i64 :=` match with the arm `k + 1 => k` and `_ => 0` | `+` pattern on an `i64` |
| `bad (x: u8) : u8 :=` match with arms `300 => 1` and `_ => 0` | literal out of range |
| `fib (n: nat) : nat :=` with arms `0`, `1` and `k + 2 => prim.add_nat (fib (prim.add_nat k 1)) (fib k)` | two steps smaller, and an argument that is not a variable |

## Choices to confirm, round 2

9. The `p + N` pattern on `nat`. The spec lists only literals among number
   patterns; without it a definition cannot recurse on a `nat`.
10. A match on a fixed-width integer always needs a catch-all arm.
11. Structural recursion is one step deep in this round, and the decreasing
    parameter must be the subject of the `match` itself. Wider forms are for a
    later round.
12. A `partial` definition is opaque in proofs even when it does not call
    itself; `partial` definitions may call each other; a `partial` constant is
    an error.
13. The table that says which result types have a value.

## Clarifications added after round 2

Readings chosen by the implementation or the test corpus where the contract
was silent, and two corrections to the contract.

Corrections:

- **Unions in the value table.** The row read "not counting fields of the
  union's own type", which gave `type Wrap := W Wrap` a value although the
  type is empty. An alternative counts only when it has no field of the
  union's own type. `Wrap` and `type Stream a := Next a (Stream a)` have no
  value.
- **`Type` and `Prop`** never have a value, also when a parameter has that
  type. Type parameters do not count as parameters for the table.

Recursion:

- A recursive call that leaves out a parameter with a default takes the
  default again, not the current value.
- A named argument takes one term: write `acc:=(prim.add_nat acc 1)`, since
  `acc:=prim.add_nat acc 1` is a named argument followed by two positional
  ones.
- A binding that renames a smaller variable (`u := t`, then `f u`) is not
  smaller. A block binding, `fn` parameter or inner pattern variable that
  reuses the name of a smaller variable hides it and is not smaller either.
- A local function may call the enclosing definition on a smaller variable.
- A pattern variable may have the name of the decreasing parameter.
- Explicit parameters that the type of the decreasing parameter mentions are
  passed unchanged at a recursive call, like the implicit ones.
- The types of other parameters, and the result type, may mention the
  decreasing parameter.
- Inside a recursive definition, an arm of a `match` on the decreasing
  parameter knows which constructor it is in, so `refl` sees more there than
  the round 1 rule promises. Nothing changes outside recursive definitions.
- A signature or default that uses the definition itself is an error.
- Definitions that call each other are "not supported yet" as soon as one
  member of the cycle is not `partial`.

`partial`:

- Opaque means the kernel never unfolds it. Equations that hold without
  unfolding it still hold: `spin (prim.add_i64 1 2) = spin 3`, and
  `wrap 3 = inc 3` when `wrap x := inc x` is an ordinary definition.
- A `partial` definition may call itself at another element type.
- A local `partial` definition is not supported yet.

Number patterns:

- A wildcard after a complete set of `nat` patterns, and the same value
  written twice (`16` and `0x10`), get the unreachable-arm warning.
- When the type of the subject is not known, a literal pattern makes it
  `i64` and a `p + N` pattern makes it `nat`.
- A number pattern on a `distinct` type or on a type variable is an error.
- `k + j`, `(k + 1) + 1` and a constructor on the left of `+` are errors
  (from the resolver or the elaborator).
- A lowercase name in a pattern is always a new variable, also when a
  constant of that name exists.
- Limit: `p + N` with `N` of about 10,000 or more exceeds the match size
  limit ("this match is too large to compile", status 1).

# Round 3 contract: operators

Everything from rounds 1 and 2 stays valid except the rules replaced here.
Spec: section 3 (operator table), section 9 (numerics), section 10 (operators
are trait operations). Traits do not exist yet (M1 step 7), so in this round
an operator is resolved from the type of its operands alone, to a `prim`
function. Programs written now keep their meaning when traits arrive.

Replaced round 1 rules: the operators `+ - * / % == != < <= > >=` and unary
`-` on any expression are supported. `^`, `@`, `..`, `|>`, `|@` and `?` stay
"not supported yet". The interpreter (`docs/run.md`) is written in the same
round and gives the `prim` functions their meaning at run time.

## Operators

| Written | Tree | Types `T` it works on | Meaning |
| --- | --- | --- | --- |
| `a + b`, `a - b`, `a * b` | `(+ a b)`, `(- a b)`, `(* a b)` | `nat`, the 8 integer types, `f32`, `f64`, `Real` | `prim.add_T a b`, `prim.sub_T a b`, `prim.mul_T a b` |
| `a / b` | `(/ a b)` | the same | `prim.div_T a b` |
| `a % b` | `(% a b)` | `nat`, the 8 integer types | `prim.mod_T a b` |
| `-a` | `(neg a)` | `i8 i16 i32 i64`, `f32`, `f64`, `Real` | `prim.neg_T a` |
| `a == b` | `(== a b)` | every type above, `bool`, `str` | `prim.eq_T a b` |
| `a != b` | `(!= a b)` | the same | `not (a == b)` |
| `a < b`, `a <= b` | `(< a b)`, `(<= a b)` | every number type, `str` | `prim.lt_T a b`, `prim.le_T a b` |
| `a > b`, `a >= b` | `(> a b)`, `(>= a b)` | the same | `b < a`, `b <= a` |

- **One type.** Both operands have one type `T`. The result of an arithmetic
  operator has type `T`; the result of a comparison is a `bool`. Mixed
  operands (`x_f32 + y_f64`, `n_nat + i_i64`) are an error: nothing converts.
- **Finding `T`.** `T` comes from the operands and from the expected type,
  anywhere in the same module-level definition, exactly as for a literal, and
  the literal defaults apply afterwards: `1 + 2` is an `i64`, `1 + 2.5` is a
  `Real`, `x + 1` has the type of `x`, and in `f (2 * 3)` the type is that of
  `f`'s parameter. If `T` is still unknown at the end of the definition, that
  is an error ("cannot infer the type of ..."), as for `fn x y: x + y` on its
  own.
- **Wrong type.** An operator on a type outside its list is an error
  (status 1; the message may say "not supported yet" where a trait will make
  it work later). Examples: `true + false`, `x % y` on floats, `-x` on a
  `nat` or an unsigned integer, `a < b` on `bool`, any operator on a union,
  record, tuple, distinct type, function or type variable.
- **Literals** keep their rules: `x + 300` with `x: u8` is an error, and
  `(neg N)` with a number directly inside is still the negative literal, so
  `-1` at `u8` is the round 1 error.
- **Negative zero.** At a float type, a negative literal whose digits are
  all zero (`-0.0`, `-0`, `-0e5`) is negative zero, a value different from
  `0.0`: floats follow IEEE 754, and `1 / -0.0` is `-inf` at run time. So
  `z1 : f64 := -0.0`, `z2 : f64 := 0.0`, `t : z1 = z2 := refl` is rejected
  from this round on (round 1 accepted it). Every other pair of literals
  that denote the same decimal number stays equal.
- **Holes.** `(_ + 1)` is already `fn x: x + 1` after the desugar pass.
- `=` is still the proposition, not a `bool`: `if x = 0 then ...` is an
  error.

The operator and the `prim` function are the same term. For variables `x`,
`y` of type `i64` these hold by `refl`: `x + y = prim.add_i64 x y`,
`(x != y) = not (x == y)`, `(x > y) = (y < x)`.

## New `prim` functions

Added to the round 1 table (`T` as stated in each row):

| Names | Type | Meaning |
| --- | --- | --- |
| `div_T`, `mod_T` for `T` in `nat` and the 8 integer types | `(T, T) -> T` | the quotient rounded toward zero, and the remainder that goes with it: `a = (a / b) * b + a % b`, and `a % b` has the sign of `a` |
| `neg_T` for `i8 i16 i32 i64` | `T -> T` | `0 - a`, wrapping |
| `neg_T`, `le_T` for `f32`, `f64`, `Real` | `T -> T`, `(T, T) -> bool` | no computation rule |
| `eq_bool` | `(bool, bool) -> bool` | |
| `eq_str`, `lt_str`, `le_str` | `(str, str) -> bool` | no computation rule |
| `append_str` | `(str, str) -> str` | no computation rule |
| `len_str` | `str -> nat` | no computation rule |
| `show_T` for `nat`, the 8 integer types, `f32`, `f64`, `Real`, `bool` | `T -> str` | no computation rule |

- **Division by zero** is not an error: `a / 0 = 0` and `a % 0 = a`, on `nat`
  and on every integer type.
- **Overflow** wraps as everywhere: for the smallest value `MIN` of a signed
  type, `MIN / -1 = MIN`, `MIN % -1 = 0` and `-MIN = MIN`.
- **What computes.** Like the round 1 integer functions, `div_T`, `mod_T`,
  `neg_T` on integers and `eq_bool` compute on literals, so the kernel
  accepts by `refl`: `7 / 2 = 3`, `(-7) / 2 = -3`, `(-7) % 2 = -1`,
  `7 % (-2) = 1`, `7 / 0 = 0`, `7 % 0 = 7`, `(3 < 5) = true`,
  `(2 + 3 == 5) = true`. Nothing is promised when an argument is a variable.
- The float and string functions have no computation rule: `1.5 + 2.5 = 4.0`
  and `("a" == "a") = true` are not proved by `refl`. Their values exist at
  run time only (`docs/run.md`).

## Untyped constants

The round 1 rule is widened. A definition or a block binding with no
parameters and no stated type is untyped when its body is built only from
numbers, names of untyped constants, the operators `+ - * / %`, unary `-` and
parentheses. Every use behaves as if the body were written there:

```
two := 2
four := two * two
half := 1 / two
a : f32 := four * 1.5     -- 6.0
b : i64 := four + 1       -- 5
c : f32 := half           -- 0.5
d : i64 := half           -- 0
```

Used where nothing fixes a type, the body takes the literal defaults. A `pub`
untyped constant is still an error.

**The default type.** Every module-level untyped constant is also elaborated
once at its default type (`i64`, or `Real` when the body has a float literal).

- When that succeeds, the result is an ordinary kernel definition `m.NAME`.
  This is what `pirx run` evaluates for an untyped `main`.
- When it fails and nothing in the module uses the constant, the error is
  reported: `bad := 1.5 % 2.5` on its own is rejected, and so is
  `big := 100000000000000000000` on its own (out of range for `i64`).
- When it fails but the constant is used, there is no error from this rule;
  each use is checked where it is. `big` above with `x : nat := big` is
  accepted. A use by another untyped constant counts when that constant is
  itself used or valid.
- An untyped block binding or `where` definition that its block never uses is
  checked at its default type in the same way.

## Examples for round 3

Accepted:

```
type List a := Nil | Cons a (List a)

sum (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => h + sum t

fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k

abs (x: i64) : i64 := if x < 0 then -x else x
clamp (x: f32, lo: f32 := 0, hi: f32 := 1) := if x < lo then lo else if x > hi then hi else x
is_even (n: nat) := n % 2 == 0
apply (f: i64 -> i64, x: i64) := f x
doubled := apply (_ * 2) 21
z : u8 := 0

t1 : sum (Cons 1 (Cons 2 (Cons 3 Nil))) = 6 := refl
t2 : fact 5 = 120 := refl
t3 : abs (-4) = 4 := refl
t4 : is_even 10 = true := refl
t5 : doubled = 42 := refl
t6 : z - 1 = 255 := refl
t7 : 2 + 3 * 4 = 14 := refl
t8 (x: i64, y: i64) : (x >= y) = (y <= x) := refl
t9 : (7 / 2, 7 % 2, -7 / 2) = (3, 1, -3) := refl
```

Rejected, each on its own (with the declarations above):

| Program | Why |
| --- | --- |
| `bad (x: f32, y: f64) := x + y` | mixed operand types |
| `bad (x: nat, y: i64) := x + y` | the same |
| `bad (a: bool, b: bool) := a + b` | `+` does not work on `bool` |
| `bad (x: f64, y: f64) := x % y` | `%` does not work on floats |
| `bad (x: u8) := -x` | unary `-` on an unsigned type |
| `bad (x: nat) := -x` | the same |
| `bad (a: bool, b: bool) := a < b` | `<` does not work on `bool` |
| `bad (o: Option i64) := o == None` | `==` on a union |
| `bad (x: a, y: a) := x + y` | `+` on a type variable (needs a trait) |
| `bad (x: i64) := if x = 0 then 1 else 2` | `=` is a proposition, not a `bool` |
| `bad := fn x y: x + y` | cannot infer the type |
| `bad (x: u8) := x + 300` | literal out of range |
| `bad : 1.5 + 2.5 = 4.0 := refl` | float arithmetic does not compute in the kernel |
| `bad (x: i64) := x ^ 2` | `^` is not supported yet |

## Choices to confirm, round 3

14. Before traits exist, an operator is resolved from the operand type to a
    `prim` function, on the built-in number types, `bool` and `str` only.
15. Integer `/` rounds toward zero and `%` has the sign of the dividend (as
    in C and StableHLO); `a / 0 = 0` and `a % 0 = a` instead of an error.
16. Unary `-` works on signed integers and floats only; `-x` on a `nat` or an
    unsigned integer is an error.
17. `%` is not defined on floats and `^` waits for a later round.
18. An untyped constant may be arithmetic on numbers and other untyped
    constants.

## Clarifications added after round 3

Readings chosen by the implementation or the test corpus where the contract
was silent.

Operators:

- **Messages.** On a built-in type outside the operator's list the error says
  the operator does not work on that type; on a union, record, tuple,
  distinct type, function, type variable or `()` it says "not supported yet"
  (traits will make it work). Mixed operands are a type mismatch. All have
  status 1.
- For an arithmetic operator a known expected type is the operand type, so
  `bad (x: i64) : bool := x + 1` reports that `+` does not work on `bool`.
- `fn x: x + 1` on its own is an `i64 -> i64`: the literal default fixes `x`.
  `fn x: -x` on its own is "cannot infer".
- Only literals are range-checked, not results: `200 + 100` at `u8` is
  accepted and is 44.
- An operator may be the subject of a `match` (`match x % 2:`,
  `match x < 3:`). An arithmetic expression is not a pattern (`2 * k`,
  `k - 1`, `1 + 1`).
- Reading, from the reader's rules: unary `-` binds tighter than `*`, `/` and
  `%`; `not x < y` is `not (x < y)`; `f 4 y:=2 + 3` is `(f 4 y:=2) + 3`; a
  line that starts with `+` or `*` continues the previous one and a line that
  starts with `-` does not; comparisons do not chain (`1 < 2 < 3` and
  `3 < 5 = true` are reader errors, status 1).
- A hole inside a theorem statement was not turned into a function in this
  round (the reader did not mark parentheses in a type position); round 4
  changes that.

Untyped constants:

- "As if written there" works on the tree. With `two := 2`, `-two` is the
  negative literal `-2` (out of range at `u8`); with `m := -(2 * 3)`, `m` at
  `u8` is "`-` does not work on `u8`".
- A body that is just the name of an untyped constant (`y := two`) is
  untyped. A body with a call, a comparison, a string or a variable is not.
- An untyped constant that uses itself, or two that use each other, are not
  untyped and get the recursion errors.
- Limit: an untyped constant of more than 100,000 tree nodes, once the
  constants it uses are put in, is "not supported yet" (give it a type).
- Errors of the default-type check come after all other errors of the module,
  and point into the constant where the invalid part was written.

# Round 4 contract: modules

Everything from rounds 1 to 3 stays valid except the rules replaced here.
Spec: section 18 ("Modules", "Collections"), section 6 ("Visibility").
`docs/resolve.md` already describes `use` for name resolution; this round
makes imported modules real for `pirx elab` and `pirx run`, and writes the
first part of `core` in Pirx (`docs/core.md`).

Replaced round 1 rule: `use` of a module other than `core` is no longer "not
supported yet".

## Loading modules

`pirx elab FILE` and `pirx run FILE` load FILE, the root module, and every
module it imports, directly or through other modules.

- **Where.** `use md.forces` names the file `md/forces.px` under the root
  directory, which is the directory of FILE. This holds for every module of
  the run: an import inside `md/forces.px` is also looked up from the root
  directory, not from `md/`.
- **Once.** A module is read, desugared, resolved and elaborated once,
  however many modules import it, and before the modules that import it. A
  type or a definition reached along two import paths is the same type and
  the same definition.
- **Cycles.** Modules that import each other, and a module that imports
  itself, are an error.
- **Errors.** A module that is not found, or the first error in any loaded
  module, stops the run with status 1. The message carries the name of the
  file it is in. Warnings of every loaded module are printed, each with its
  own file name.
- **Output.** `pirx elab` prints the `NAME : TYPE` lines of the root module
  only. `main` is looked for in the root module only.
- `pirx resolve` keeps its own behaviour (`docs/resolve.md`).

## What an importing module sees

Exactly the public names of the imported module, by the three forms of
`docs/resolve.md`: `use M` (every public name, and `M.name`), `use M (a, b)`
(the listed names), `use M as f` (`f.name` only). A private name of another
module cannot be reached in any way.

| Public thing | What importers can do with it |
| --- | --- |
| `pub` definition (it states its result type) | call it, use it as a value; it unfolds in proofs like a local definition, so `refl` computes through it |
| `pub partial` definition | call it; it is opaque, as in its own module |
| `pub` union | use the type, its constructors (in expressions and patterns) |
| `pub` record | use the type, build values, read fields, match on it |
| `pub` distinct type | use the type and `cast` in both directions |
| `pub` alias | use the name; it is interchangeable with the type it names |

- A public definition may mention a private type in its signature. Importers
  can pass such values around but cannot name the type.
- An untyped constant cannot be public (round 1), so none crosses a module.
- **Record values without an expected type** are resolved by field names
  among the record types the module can name: its own and the public ones of
  the modules it imports with `use M` or `use M (...)`.
- **Qualified names** work in every position a name does: `f.lj 1 2`,
  `f.Shape`, `f.Circle 1` as an expression and as a pattern, `md.forces.lj`.
- A module's own definition of a name hides an imported one; two imports of
  one name are ambiguous only when the name is used (`docs/resolve.md`).
- Names of different modules never clash in the kernel: two modules may each
  have a private `helper`, and each may define a type `Shape`. The root
  module's definitions keep the kernel names `m.NAME`.

## `core`

`core` is a set of modules written in Pirx and shipped inside the compiler.
`docs/core.md` lists them. Every module starts as if it began with these
rows:

```
use core.lists (List, Nil, Cons)
use core.lists as lists
use core.maps (Map)
use core.maps as maps
use core.options as options
use core.results as results
use core.strings as strings
```

- These names sit in the `core` layer of name resolution, below a module's
  own names and below its imports: a module may define its own `List`,
  `Nil`, `lists` or `Map`, or import one, with no message, and then its own
  is used everywhere in that module.
- `Option`, `Some`, `None`, `Result`, `Ok`, `Err` stay as in round 1.
- Writing `use core.lists` (any form) is allowed and behaves like `use` of
  any module: `use core.lists` brings every public name of the module in
  unqualified.
- `lists.nope` is an error: the name must be public in `core.lists`.
- A `core` module is an ordinary module: its definitions are checked by the
  kernel like any others and unfold in proofs.
- **Cost.** A program that uses nothing from `core` must not pay for it:
  `pirx elab` on a one-line module stays under 50 milliseconds, and a module
  that uses `lists` and `maps` elaborates in well under a second.

## Holes in a type position

Until this round the reader did not mark parentheses that own a hole when
they stood in a type position, so a hole in a theorem statement was an error
(`t : apply (_ * 2) 21 = 42 := refl`). From this round the reader writes
`(paren e)` there too, as in any expression (`docs/reader.md`, `docs/desugar.md`),
and the statement above is accepted. Nothing else in the reader changes.

## Examples for round 4

Files, with `main.px` as the root:

```
-- geo/shapes.px
pub type Shape := Circle (r: i64) | Rect (w: i64, h: i64)
pub Size := record { w: i64, h: i64 := 1 }
pub Meters := distinct i64
pub area (s: Shape) : i64 :=
  match s:
    Circle r => 3 * r * r
    Rect w h => w * h
scale : i64 := 2
pub double (x: i64) : i64 := x * scale
helper (x: i64) : i64 := x

-- geo/more.px
use geo.shapes
pub total (a: Shape, b: Shape) : i64 := area a + area b
helper (x: i64) : i64 := x + 1
pub bump (x: i64) : i64 := helper x

-- main.px
use geo.shapes
use geo.more as more
t1 : area (Rect 2 3) = 6 := refl
t2 : more.total (Circle 1) (Rect 1 1) = 4 := refl
t3 : double 4 = 8 := refl
t4 : more.bump 1 = 2 := refl
s : Size := {w := 3}
m : Meters := cast Meters 5
t5 : lists.length (Cons 1 (Cons 2 Nil)) = 2 := refl
main := (area (Circle 2), s, more.total (Circle 1) (Rect 2 2), lists.rev (lists.range 0 3))
```

`pirx run main.px` prints
`(12, {w := 3, h := 1}, 7, Cons 2 (Cons 1 (Cons 0 Nil)))`.

Rejected, each as a change to `main.px`:

| Change | Why |
| --- | --- |
| `x := helper 1` | `helper` is private in `geo.shapes` |
| `x := scale` | the same |
| `x := more.helper 1` | not public in `geo.more` |
| `use geo.nothing` | module not found |
| `x := total (Circle 1) (Circle 1)` | `geo.more` was imported with `as`, so `total` is not in scope |
| `geo/shapes.px` gets `use geo.more` | the two modules import each other |
| `geo/shapes.px` gets `bad : i64 := true` | an error in a loaded module, reported with its file name |
| `x := lists.nope 1` | not public in `core.lists` |

## Choices to confirm, round 4

19. Module files are looked up from the directory of the file given on the
    command line, for every module of the run (no package manifest yet).
20. A public definition may mention a private type.
21. `core` reaches a module through the fixed `use` rows above: types and
    list constructors unqualified, functions through the namespaces `lists`,
    `maps`, `options`, `results`, `strings`. The plural names keep them apart
    from the types (`str`, `Map`) and from the array functions the spec
    reserves (`map`, `filter`, `fold`, `sum`).

## Clarifications added after round 4

Readings chosen by the implementation or the test corpus where the contract
was silent.

Loading:

- "Module not found" is reported at the `use` row, in the importing file. A
  cycle is reported at the `use` row that closes it and names the modules.
- Warnings are printed in load order, imported modules first.
- An imported module may itself have a `main`; only the root's is run, and
  the root's own `main` hides an imported one.
- Kernel names: `m.NAME` in the root module and `PATH:NAME` in a module
  `PATH` (`geo.shapes:area`, `core.lists:length`).

Names:

- **Record values by field names** look at the module's own record types and
  at every public record type of a module imported with `use M` or
  `use M (...)`, whatever names are listed; a module imported only with
  `use M as f` adds none. Records of `core` are looked at last.
- A value of a private type of another module can be bound, passed and
  returned; its type cannot be written. In messages such a type shows as
  `PATH.NAME`.
- A public theorem of another module can be used as a proof.
- A module's own definition named `lists` hides the namespace, so
  `lists.length` is then a field access on that value.

`core`:

- `core.lists.length` works by its full path without a `use` row;
  `core.lists.nope` and `lists.nope` are errors.
- An explicit `use core.lists` puts the module's names in the import layer,
  so they can be ambiguous with another import's names.
- `use core.X` for an `X` that is not a `core` module yet (`use core.math`)
  is accepted and adds nothing, because `core` is not complete. The names of
  `Pirx/Resolve/Prelude.lean` stay known to name resolution in the same way.
- A program loads only the `core` modules whose names it mentions.
- `pirx resolve` on its own still uses the fixed name list and does not check
  names inside `core` namespaces.
- No user module can have a path that starts with `core`.

Holes in a type position: only a `_` inside parentheses is a hole; the desugar
pass now walks result types, parameter types, binding types and `cast` types.

# Round 5 contract: `core.kernel` and `embed`

Everything from rounds 1 to 4 stays valid. This round adds one `core` module
with built-in functions (`docs/core-kernel.md`) and one expression form.

- **One more implicit row.** Every module that is not a `core` module also
  starts with `use core.kernel as kernel`, in the `core` layer like the other
  rows. A module's own `kernel`, or an imported one, hides it.
- **`embed "PATH"`** is an expression of type `str` (`docs/core-kernel.md`,
  "`embed`"). `embed` is not a function: it has no value on its own and takes
  exactly one string literal. A module's own definition named `embed` hides
  the form.
- **`partial`.** In the table of result types that have a value (round 2),
  `kernel.Env` has one: the empty environment.
- The functions of `core.kernel` are built in. Like the string functions they
  have no computation rule: `refl` does not see through them.
- A program that does not mention `kernel` or `embed` pays nothing for them.
