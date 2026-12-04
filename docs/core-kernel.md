# `core.kernel`: kernel terms as data (track V step 3d)

A Pirx program can build kernel terms as ordinary values and ask the kernel
about them: check a term against a type, infer a type, reduce, compare, and
grow an environment of checked declarations. This is the gate of the proof
search system (PLAN, track V): whatever the search proposes is a `Term`, and
only what `kernel.check` accepts counts.

The kernel is the one of `docs/kernel.md`, the same code that checks every
Pirx program; nothing here adds to it or changes it. The terms a program
builds are *object-level* data: checking one does not prove anything in the
program's own types. The text format of terms and declarations is that of
`docs/kernel-format.md`.

Module `core.kernel`; every module sees it as the namespace `kernel`, by one
more implicit row (`docs/elab.md`, round 5):

```
use core.kernel as kernel
```

A program that wants the constructors unqualified writes `use core.kernel`.

## Types

```
pub type Level := LZero | LSucc Level | LMax Level Level | LIMax Level Level | LParam str

pub type Term :=
  Var nat                  -- bound variable, de Bruijn index: 0 is the nearest binder
  | Sort Level             -- (sort L); Prop is Sort LZero, Type is Sort (LSucc LZero)
  | Const str (List Level) -- a constant with its level arguments
  | App Term Term
  | Lam Term Term          -- (fn (x A) b): the binder's type, then the body
  | Pi Term Term           -- (pi (x A) B)
  | Let Term Term Term     -- (let (x A v) b): type, value, body
  | NatLit nat
  | StrLit str

pub type Kind := Axiom | Def | Theorem | Opaque | Inductive | Constructor | Recursor | Quot
```

`kernel.Env` is a built-in type: an environment of checked declarations. It
is a value like any other (immutable; adding a declaration gives a new
environment). `pirx run` prints one as `<env>`. For the `partial` rule of
`docs/elab.md` round 2, `kernel.Env` has a value (the empty environment).

Binders carry no names. `Term` and `Level` are ordinary unions: programs
match on them and build them freely.

**Contexts.** Several functions take `ctx: List Term`, the types of the free
variables of the term: `Var 0` has the type at the head of `ctx`, `Var 1` the
next one, and so on. The type at position `i` may itself use the variables
after it (its `Var 0` is position `i + 1`). A closed term has `ctx` `Nil`.
A result is expressed in the same context.

## Functions

The environment comes last. Failures are values: `Err MESSAGE`, where the
message is the kernel's own text (not fixed; tests look only at `Ok` or
`Err`).

| Function | Meaning |
| --- | --- |
| `empty : Env` | no declarations |
| `load (text: str, env: Env) : Result str Env` | run every command of a kernel text (`docs/kernel-format.md`) on top of `env`: declarations are added, checks are checked, `nf` prints nothing. The first error stops it: `Err "LINE:COL: MESSAGE"`. |
| `add_def (name: str, type: Term, value: Term, env: Env) : Result str Env` | check that the closed `value` has the closed type `type`, then add it as a definition with no level parameters. An existing or malformed name is an `Err`. |
| `add_axiom (name: str, type: Term, env: Env) : Result str Env` | check that `type` is a type, then add an axiom |
| `check (type: Term, value: Term, env: Env) : Result str ()` | `Ok ()` exactly when `type` is a well-typed type and `value` is well typed with that type (up to the kernel's equality). Both closed. Nothing is added. |
| `infer (ctx: List Term, t: Term, env: Env) : Result str Term` | check `t` and return a type of it |
| `whnf (ctx: List Term, t: Term, env: Env) : Result str Term` | check `t` and reduce it until its head is fixed (weak head normal form) |
| `normalize (ctx: List Term, t: Term, env: Env) : Result str Term` | check `t` and return its normal form, as the `nf` command computes it |
| `is_def_eq (ctx: List Term, a: Term, b: Term, env: Env) : Result str bool` | both are well typed; whether the kernel finds them equal |
| `limit (steps: nat, env: Env) : Env` | the same declarations, with a work limit: each later call that takes this environment gives `Err` once it has used about `steps` kernel steps. The limit carries over to environments made from it. Without it the kernel's standard budget applies. |
| `names (env: Env) : List str` | the names of all constants, in the order they were added (an inductive type, then its constructors, then its recursor) |
| `kind (name: str, env: Env) : Option Kind` | `None` for an unknown name |
| `type_of (name: str, env: Env) : Option Term` | the constant's type; its level parameters appear as `LParam` |
| `value_of (name: str, env: Env) : Option Term` | the value of a definition, theorem or opaque constant; `None` otherwise |
| `level_params (name: str, env: Env) : List str` | empty for an unknown name |
| `constructors (name: str, env: Env) : List str` | the constructors of an inductive type, in order; empty otherwise |
| `show (t: Term) : str` | the term in the text format, exactly as the `nf` command prints terms: binders named `x0`, `x1`, ... by depth, function types as `pi`, `(sort L)`, applications flat. A variable with no binder in the term prints as `#N`, `N` counted from the outside of the term. |
| `parse (text: str, env: Env) : Result str Term` | read one closed term in the text format; names are looked up in `env` (a bare name that is not bound must be a constant with no level parameters, as in the format) |
| `same (a: Term, b: Term) : bool` | the same term, node by node |
| `hash (t: Term) : nat` | a number below 2^64; equal for terms that are `same`. Its values are not fixed across compiler versions. |

- `infer` and `whnf` may return any of several equal terms; tests compare
  their results with `is_def_eq`, or `normalize` them first. `normalize` and
  `show` are exact.
- A term that is not well formed for its context (a `Var` beyond the
  context, an unknown constant, a wrong number of level arguments, an
  `LParam`) is an `Err`, never a crash. Terms given to these functions have
  no level parameters; `type_of` and `value_of` are the only source of
  `LParam`, and a program replaces them before using the term.
- All functions are pure: the same arguments give the same result.
- None of them has a computation rule in a program's own proofs (`refl`
  never sees through `kernel.check`); they have values at run time only.
- Cost: converting a `Term` for the kernel is proportional to its size. A
  loop that makes 100,000 calls of `check` on small terms must finish within
  the test runner's time limit.

## `embed`

```
embed "PATH"
```

An expression of type `str`: the text of the file `PATH`, read when the
module is elaborated (spec section 12). `PATH` is a string literal, relative
to the directory of the module's own file; it may not be absolute or contain
`..`. A missing file, a path outside the rule, an argument that is not a
string literal, or a file that is not UTF-8 is an error (status 1). The
result is an ordinary string: `prim.len_str (embed "x.txt")` is the file's
size in bytes.

## Example

`shelf.pk`, next to the program:

```
(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))
(def add () (-> Nat (-> Nat Nat))
  (fn (m Nat) (fn (n Nat)
    ((@ Nat.rec 1) (fn (k Nat) Nat) m (fn (k Nat) (fn (r Nat) (Nat.succ r))) n))))
```

The program:

```
use core.kernel

one : Level := LSucc LZero
nat_t : Term := Const "Nat" Nil
num (n: nat) : Term :=
  match n:
    0 => Const "Nat.zero" Nil
    k + 1 => App (Const "Nat.succ" Nil) (num k)
plus (a: Term, b: Term) : Term := App (App (Const "add" Nil) a) b
eq_nat (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons one Nil)) nat_t) a) b
refl_nat (a: Term) : Term := App (App (Const "Eq.refl" (Cons one Nil)) nat_t) a

env : Result str Env := load (embed "shelf.pk") empty

good (e: Env) : bool := results.is_ok (check (eq_nat (plus (num 1) (num 1)) (num 2)) (refl_nat (num 2)) e)
bad (e: Env) : bool := results.is_ok (check (eq_nat (plus (num 1) (num 1)) (num 3)) (refl_nat (num 3)) e)

report (e: Env) : str :=
  strings.join "\n" (Cons (prim.show_bool (good e)) (Cons (prim.show_bool (bad e))
    (Cons (results.or_else "?" (results.map show (normalize Nil (plus (num 1) (num 1)) e)))
    (Cons (results.or_else "?" (results.map show (normalize (Cons nat_t Nil) (plus (Var 0) (num 1)) e)))
    (Cons (show (Lam nat_t (Lam nat_t (plus (Var 1) (Var 0)))))
    (Cons (strings.join " " (names e)) Nil))))))

main : str :=
  match env:
    Ok e => report e
    Err msg => msg
```

`pirx run` prints:

```
true
false
2
(Nat.succ #0)
(fn (x0 Nat) (fn (x1 Nat) (add x0 x1)))
Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add
```

(The kernel prints a numeral built from `Nat.zero` and `Nat.succ` as a
number once `Nat` is declared in its standard form.)

## Tests

Through programs, like the rest of `core`: output cases in `Tests/run`
(helper files next to the case, in a subdirectory), and `Tests/elab` for
what must be accepted or rejected at compile time.

## Choices to confirm

K1. Kernel terms are a plain Pirx union with de Bruijn indices and no binder
    names; the environment is a built-in opaque type.
K2. The gate functions are built in and have no computation rule in a
    program's own proofs.
K3. `embed` reads a file at compile time, relative to the module's file,
    never outside its directory.
K4. `limit` attaches the work limit to the environment.
