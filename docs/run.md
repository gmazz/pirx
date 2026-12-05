# Interpreter contract, round 1 (M1 step 13, track V step 3b)

`pirx run FILE` elaborates one module (`docs/elab.md`) and evaluates its
definition `main`. This round covers everything the elaborator accepts after
its round 3: definitions, recursion, `partial`, `match`, records, unions,
closures, numbers, strings. There are no effects yet, so a program's only
output is the value of `main`.

Spec sections: 9 (numerics), 15 ("Interpreter": the interpreter is the
reference behavior that the backends are tested against), 16 (strings).
Where this file and the spec differ, this file wins for the round and the
difference is listed under "Choices to confirm".

## Interface

```
pirx run [--steps N] FILE
```

| Outcome | Standard output | Standard error | Exit status |
| --- | --- | --- | --- |
| success | the value of `main` (see "Printing") | warnings, as `pirx elab` prints them | 0 |
| an error in the program: anything `pirx elab` reports with status 1; no `main`; `main` has parameters | nothing | `FILE:LINE:COL: error: MESSAGE` | 1 |
| internal error: `pirx elab` would exit with status 2, or the interpreter meets something it cannot run | nothing | `FILE:LINE:COL: internal error: MESSAGE` | 2 |
| the step limit is reached (only with `--steps`) | nothing | `FILE: error: step limit reached` | 3 |

- Status 2 is always a compiler bug. Every program that `pirx elab` accepts
  and that has a `main` without parameters must run.
- `--steps N` (a positive decimal number) stops the run after `N` steps. What
  counts as a step is the interpreter's choice, within these bounds: a
  program that never stops reaches every limit, and a program that makes
  fewer than 1,000 calls stays under `--steps 1000000`. Without `--steps`
  there is no limit.
- Any other command line prints the usage text and exits with status 2, like
  the other subcommands.

Code: `Pirx/Run.lean` and `Pirx/Run/*.lean`. The interpreter is not trusted
and must not change the trusted kernel files. `pirx elab` keeps its output and
its statuses.

## `main`

`main` is a module-level definition with no parameters, explicit or implicit
(`pub` or not). Its type may be stated or inferred. An untyped constant
(`main := 7 / 2`) is evaluated at its default type (`i64`, or `Real` when it
contains a float literal).

## What runs

The interpreter runs the kernel declarations that the elaborator produced and
the kernel checked, not the source trees, so what runs is what was checked.

- Types and proofs are erased: they are never evaluated and cost nothing.
- These have a native meaning instead of their kernel definition: `nat` and
  its arithmetic, the eight integer types, `f32`, `f64`, `Real`, `str`, and
  every `prim` function.
- A `partial` definition runs its checked body (the kernel declaration
  `m.NAME.body`, `docs/elab.md` round 2), with calls to itself and to other
  `partial` definitions running the same way.
- Everything else (constructors, `match`, recursion compiled to recursors,
  closures) runs as its kernel term says.

How values are represented, and whether the terms are first translated to
another form, is the implementer's choice.

## Evaluation order

A program has one value whatever the order of evaluation. Order matters only
for a program with a `partial` definition that does not stop, and for cost.
The interpreter is strict:

- **Calls.** The arguments of a call are evaluated before the call, left to
  right, whether the function uses them or not.
- **Blocks.** A binding in a block, a `let` or a `where` is evaluated when it
  is reached, in order, whether it is used later or not. A local function is
  a value: its body is evaluated only when it is called.
- **Branches.** `if c then a else b` evaluates `c` and then only the chosen
  branch. A `match` evaluates its subject once and then only the chosen arm.
- **`and`, `or`.** `a and b` does not evaluate `b` when `a` is `false`;
  `a or b` does not evaluate `b` when `a` is `true`.
- **Functions.** The body of an `fn` or of a definition is evaluated only
  when it is called with all its arguments.
- **Recursion.** A recursive definition makes exactly the calls its source
  makes. A search that returns at the first hit does not visit the rest of
  the list, and a lookup in a tree follows one path.
- **Tail calls.** A call in tail position does not grow the stack, so a
  `partial` loop runs any number of rounds in constant space.
- **Constants.** A module-level constant is evaluated the first time it is
  used and never again. One that `main` never reaches is not evaluated.

## Numbers at run time

- **`nat`** has no upper limit. `prim.sub_nat` stops at 0.
- **Fixed-width integers** wrap. Every integer and `nat` operation gives the
  value the kernel computes for it: if `pirx elab` accepts
  `check : E = V := refl`, then `main := E` prints `V`. This holds for
  operators, `prim` calls and user definitions alike.
- **`f64`** is IEEE 754 binary64 and **`f32`** is binary32, each operation
  rounded to nearest, ties to even. **`Real`** is `f64` in the interpreter.
- A float literal is the representable value nearest to the decimal number
  written (ties to even); for `f32` the nearest `f32`, not the nearest `f64`
  rounded again. An integer literal at a float type is read the same way.
- A negative literal whose digits are all zero (`-0.0`, `-0` at a float
  type) is negative zero (`docs/elab.md`, round 3).
- `+ - * /` and unary `-` on floats are the IEEE operations: `1.0 / 0` is
  `inf`, `0.0 / 0` is `nan`. Comparisons are the IEEE ones: every comparison
  with `nan` is `false`, so `x != x` is `true` for a `nan`; `0.0 == -0.0` is
  `true`.

## Strings at run time

A `str` is a sequence of bytes holding UTF-8 text. The functions of this
round (`docs/elab.md`, round 3):

| Function | Meaning |
| --- | --- |
| `prim.append_str a b` | `a` followed by `b` |
| `prim.len_str s` | the number of bytes, as a `nat` |
| `prim.eq_str a b` | the same bytes |
| `prim.lt_str a b`, `prim.le_str a b` | byte by byte; a proper prefix is smaller |
| `prim.show_T x` | the text that `pirx run` prints for `x` (below), for `T` in `nat`, the 8 integer types, `f32`, `f64`, `Real` and `bool` |

## Printing

On success `pirx run` prints the value of `main` and a newline.

**A `main` of type `str`** prints the bytes of the string as they are, then a
newline. Everywhere else the value is printed by its type:

| Type | Printed as |
| --- | --- |
| `bool` | `true`, `false` |
| integer types, `nat` | decimal digits, with `-` for a negative value |
| `f32`, `f64`, `Real` | see "Floats" |
| `str` inside another value | in double quotes, with `\\ \" \n \t \r \0` escaped as the reader reads them, and every other byte as it is |
| `()` | `()` |
| tuple | `(a, b, c)` |
| record | `{f := a, g := b}`, every field in the order of the declaration |
| union | the constructor name, then each field after a space: `Rect 2.0 3.0`, `None`. Field names are not printed. |
| distinct type | as the value it was made from |
| function | `<fn>` |
| a type | `<type>` |
| a proof | `<proof>` |

A field of a constructor is put in parentheses when it is a constructor with
at least one field or a number whose text starts with `-`:
`Cons 1 (Cons 2 Nil)`, `Some (-1)`, `Some (Some 2)`, `Some (1, 2)`,
`Some "x"`. Nothing else gets parentheses: `(-1, 2)`, `{x := -1}`.

**Floats.** A float prints as the shortest decimal number that reads back as
the same value (for `f32`, the same `f32`). When several numbers of that
length do, it is the one nearest to the exact value, and of two equally near
the one whose last digit is even. With digits `d1 d2 ... dk` (no
trailing zero) and the value equal to `d1.d2...dk` times `10^e`:

- for `-4 <= e < 16`: without an exponent and with at least one digit on each
  side of the point: `1.0`, `100.0`, `0.5`, `123.456`, `0.0001`,
  `1000000000000000.0`;
- otherwise: the digits, with a point after the first when there are several,
  then `e` and the exponent: `1e16`, `1.5e-7`, `6.02e23`, `1e-5`;
- `0.0`, `-0.0`, `inf`, `-inf`, `nan`.

For `f64` this is what Python's `repr` prints, except that an exponent has no
`+` and no leading zero (`1e16`, not `1e+16`; `1e-5`, not `1e-05`).

## Capacity

These must work, each within the test runner's time limit (20 seconds per
case on the development machine):

- a recursion that is not a tail call, 1,000,000 calls deep (on a `nat` or on
  a list);
- a `partial` loop of 3,000,000 rounds;
- building a list of 300,000 elements, taking its length, and printing a
  value nested 100,000 deep.

The interpreter must not depend on the size of the native stack for any of
this.

## Examples

With these declarations:

```
type List a := Nil | Cons a (List a)
type Shape := Circle (r: f64) | Rect (w: f64, h: f64)
Atom := record { pos: f64, charge: i64 := 0 }
Meters := distinct f64

range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)

sum (xs: List nat) : nat :=
  match xs:
    Nil => 0
    Cons h t => h + sum t

partial collatz (n: nat, steps: nat) : nat :=
  if n == 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)

partial spin (x: i64) : i64 := spin x
```

| `main` | Printed |
| --- | --- |
| `main := sum (range 5)` | `10` |
| `main := range 3` | `Cons 2 (Cons 1 (Cons 0 Nil))` |
| `main := collatz 27 0` | `111` |
| `main := (1 + 2, 7 / 2, -7 % 3, 2.5 * 2)` | `(3, 3, -1, 5.0)` |
| `main : u8 := 200 + 100` | `44` |
| `main : nat := 10 - 20` | `0` |
| `main := 10 - 20` | `-10` |
| `main : str := "a\tb"` | `a`, a tab, `b` |
| `main := Some "a\tb"` | `Some "a\tb"` |
| `main := prim.append_str "n = " (prim.show_i64 (6 * 7))` | `n = 42` |
| `main : Atom := {pos := 1.5}` | `{pos := 1.5, charge := 0}` |
| `main := (Rect 2 3, cast Meters 2.5, ())` | `(Rect 2.0 3.0, 2.5, ())` |
| `main := (-1, Some (-1), Some (Some 2))` | `(-1, Some (-1), Some (Some 2))` |
| `main := 0.1 + 0.2` | `0.30000000000000004` |
| `main : f32 := 0.1` | `0.1` |
| `main := 1.0 / 0` | `inf` |
| `main := fn (x: i64): x` | `<fn>` |
| `main := if true then 1 else spin 0` | `1` |
| `main := false and (spin 0 == 0)` | `false` |

Status 3 with `--steps 1000000` (and no end without it):

| `main` | Why |
| --- | --- |
| `main := spin 0` | never stops |
| `main := (fn (x: i64): 0) (spin 0)` | an argument is evaluated before the call |

Status 1: a module with no `main`; `main (x: i64) := x`; any program that
`pirx elab` rejects.

## Tests

`Tests/run_interp.sh` runs the corpus in `Tests/run`:

| Case | Passes when |
| --- | --- |
| `accept/NAME.px` with `accept/NAME.out` | `pirx run` exits 0 and its standard output is exactly `NAME.out` |
| `reject/NAME.px` | `pirx run` exits 1 |
| `limit/NAME.px` | `pirx run --steps 1000000` exits 3 |

## Choices to confirm

R1. Until effects exist (`IO`, `do`: M1 step 12), a program prints by being
    the value of `main`; a `main` of type `str` is printed as plain text.
R2. The interpreter runs the checked kernel terms with native numbers and
    strings, not the source trees.
R3. Evaluation is strict, with only the chosen branch of `if` and `match`
    evaluated, and `and` / `or` skipping their second operand when the first
    decides.
R4. `Real` is `f64` in the interpreter.
R5. The print format above, including the float format.
R6. The string functions and `prim.show_T` are provisional names until `core`
    is written in Pirx and `Show` exists.

## Clarifications added after round 1

Readings chosen by the implementation or the test corpus where the contract
was silent.

Running:

- **Steps** count calls: entering a function, and reading the result of a
  recursive call in a structural definition.
- `--steps N` comes before FILE.
- **`main`.** Any parameter makes `main` an error: a unit parameter, one with
  a default, a brace parameter, or an implicit type as in
  `main : Option a := None`. "No `main`" is reported at line 1, column 1. A
  file that cannot be read or does not parse gives status 1, as with
  `pirx elab`.
- **An untyped `main`** runs the kernel definition `m.main` that the
  elaborator makes at the default type (`docs/elab.md`, round 3). If `main`
  is not valid at its default type, that is an error with status 1.
- **Defaults.** The default of a parameter is evaluated at each call that
  leaves the parameter out, like any argument, and never at a call that gives
  it.
- **`a > b`** is `b < a`, so `b` is evaluated first. Only a program in which
  one operand never stops can tell.
- A constant with only type parameters (`empty : List a := Nil`) is evaluated
  once, like any constant.

Printing:

- Only a `main` whose type is `str` itself (or an alias of it) prints as plain
  text. A distinct type made from `str` prints in quotes.
- A value of a distinct type prints exactly as the value it was made from,
  including the parentheses it gets as a constructor field.
- A record as a constructor field gets no parentheses (`Some {x := 1}`), and
  a tuple only its own (`Some (1, 2)`). `-inf` and `-0.0` start with `-`, so
  `Some (-0.0)`.

Known limits of this round:

- Arithmetic on the fixed-width integers is slow: a `partial` loop with four
  `i64` operations per round does about 400,000 rounds per second. Recursion
  on `nat` and on lists does about 2,500,000 calls per second.
- A recursion 1,000,000 deep on a list takes about 460 MB.
- A union field whose type is a function returning the union itself cannot
  be run (the elaborator does not accept such a type yet).
- Fixed 2026-12-05: a structurally recursive definition took about four
  times longer to prepare for each parameter beyond the decreasing one. The
  cause was in the kernel's comparison of levels: a chain
  `imax a1 (imax a2 ...)` of closed levels doubled at every link. Now
  `imax a b` is read as `max a b` as soon as `b` is never `0`. A definition
  with 40 parameters prepares in 0.01 s (cases `rec_many_params_*` in
  `Tests/run`, `lvl_imax_chain` in `Tests/kernel`).
- Changing one field of a record copies it: 4.7 microseconds for 13 fields,
  against 1.3 for a union rebuilt after one match (measured 2026-12-05,
  `scratch/net-dev/bench_rec.px`). A program that updates its state at every
  step is faster with the state in a union.
- Definitions that call each other must all be `partial`.
