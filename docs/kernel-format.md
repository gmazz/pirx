# Kernel text format and round 1 contract (M1, steps 2 and 3)

The kernel has no surface syntax of its own, so it is tested through a small
text format for declarations. `docs/kernel.md` gives the rules (sections 1 to
4 are in scope for round 1); this file fixes the format, the command-line
behavior and what round 1 includes.

## Round 1 scope

In: levels; terms; the environment; axioms, definitions, theorems and opaque
constants; type inference (rules var, const, sort, pi, fn, app, let, conv, nat,
str); definitional equality with β, δ, ζ, η, proof irrelevance and level
equality.

Out, for round 2: inductive declarations, recursors and ι, record η, literal
arithmetic and the unary reading of literals, the unfolding of string literals,
quotients.

Literals in round 1: a number `n` has type `Nat` and a string has type
`String`, where `Nat` and `String` are whatever constants of those names the
file has declared (an error when missing: "literal needs a constant `Nat`").
Two literals are equal only when they are the same literal.

## Command line

`pirx kernel FILE` reads FILE, runs its commands in order and stops at the
first error: `FILE:LINE:COL: error: MESSAGE` on standard error, exit status 1.
The position is that of the command, or of a more precise place inside it.
With no error the exit status is 0 and standard output holds one line per `nf`
command. Files use the extension `.pk`.

## Syntax

S-expressions. `--` starts a comment that runs to the end of the line. Names
are sequences of letters, digits, `_`, `.` and `'` that do not start with a
digit. Numbers are decimal digits. Strings are in double quotes with the
escapes `\\ \" \n \t`.

```
level ::= NUMBER                 0, 1, 2, ...  (n is succ applied n times to 0)
        | NAME                   a level parameter of the current command
        | (succ level)
        | (max level level)
        | (imax level level)

term  ::= NAME                   a bound variable, else a constant with no level arguments
        | (@ NAME level ...)     a constant with its level arguments
        | (sort level)
        | Prop                   (sort 0)
        | Type                   (sort 1)
        | (Type level)           (sort (succ level))
        | (fn (NAME term) term)  abstraction: binder name, its type, body
        | (pi (NAME term) term)  dependent function type
        | (-> term term)         function type whose result does not mention the argument
        | (let (NAME term term) term)    name, type, value, body
        | NUMBER | STRING        literals
        | (term term ...)        application, left associated: (f a b) is ((f a) b)
```

`fn`, `pi`, `let`, `sort`, `Type`, `Prop`, `->`, `@`, `succ`, `max`, `imax` are
reserved and cannot be used as names. A binder hides a constant or an outer
binder of the same name. A bare constant name must have no level parameters;
otherwise the count given with `@` must match.

## Commands

`(LEVELS)` is a parenthesized list of level parameter names, possibly empty.

| Command | Meaning |
| --- | --- |
| `(axiom NAME (LEVELS) TYPE)` | declare an axiom |
| `(def NAME (LEVELS) TYPE VALUE)` | declare a definition |
| `(theorem NAME (LEVELS) TYPE VALUE)` | declare a theorem; TYPE must be a proposition |
| `(opaque NAME (LEVELS) TYPE VALUE)` | declare an opaque constant |
| `(check-type (LEVELS) TERM TYPE)` | TERM and TYPE are well typed and TERM has type TYPE (up to `≡`) |
| `(check-eq (LEVELS) A B)` | A and B are well typed and `A ≡ B` |
| `(check-neq (LEVELS) A B)` | A and B are well typed and `A ≡ B` does not hold |
| `(check-level-eq (LEVELS) L1 L2)` | the levels are equal for every value of the parameters |
| `(check-level-neq (LEVELS) L1 L2)` | they are not |
| `(check-level-le (LEVELS) L1 L2)` | `L1 ≤ L2` for every value of the parameters |
| `(check-level-nle (LEVELS) L1 L2)` | not so |
| `(nf (LEVELS) TERM)` | TERM is well typed; print its normal form |

A failed check is an error like any other. All terms in commands are closed:
they use only constants and their own binders.

## Errors that must be reported

- malformed input; an unknown command; a reserved word used as a name;
- a name that is neither bound nor declared ("unknown name `x`"); this is also
  what a definition that mentions itself gets;
- a name declared twice; a level parameter listed twice; a level name that is
  not a parameter of the command;
- the wrong number of level arguments for a constant;
- an application whose head does not have a function type;
- an argument whose type is not `≡` to the parameter type;
- a binder type, a declaration's type or a `let` type that is not a type (its
  own type is not a `Sort`);
- a `def`, `theorem`, `opaque` or `let` value whose type is not `≡` to the
  stated type;
- a `theorem` whose type is not a proposition;
- a literal with no `Nat` or `String` constant declared;
- a failed `check-` command;
- running out of the checker's step budget (it must never loop forever or
  crash).

## Normal form and printing (`nf`)

The normal form is reached by applying β, ζ and δ everywhere, also under
binders and inside types, until none applies. Theorems, opaque constants and
axioms are not unfolded. η is not applied. Literals stay as they are.

Printing:

- binders are renamed by depth: the outermost binder in the printed term is
  `x0`, a binder inside it `x1`, and so on (`(fn (x0 A) (fn (x1 B) x0))`);
- function types always print as `(pi (xN A) B)`, never as `->`;
- universes print as `(sort L)`; a level with no parameters prints as a number;
  a single parameter prints as its name, `(succ u)`, `(max u v)` and
  `(imax u v)` print in that form after simplification (tests avoid depending
  on the printed form of other level expressions);
- a constant prints as `NAME` or `(@ NAME L ...)`;
- applications print flat: `(f a b)`;
- one space between items, no line breaks.

## Examples

```
(axiom A () Type)
(axiom a () A)
(def id (u) (pi (T (sort u)) (-> T T)) (fn (T (sort u)) (fn (x T) x)))
(check-type () ((@ id 1) A a) A)
(check-eq () ((@ id 1) A a) a)
(nf () (fn (y A) ((@ id 1) A y)))
(check-eq () (fn (f (-> A A)) (fn (x A) (f x))) (fn (f (-> A A)) f))
(axiom P () Prop)
(axiom p () P)
(axiom q () P)
(check-eq () p q)
(axiom b () A)
(check-neq () a b)
(check-level-eq (u v) (max u v) (max v u))
(check-level-eq (u) (imax u 0) 0)
(check-level-le (u) u (succ u))
(check-type (u) (sort u) (sort (succ u)))
(check-type () (pi (x A) P) Prop)
```

This file is accepted and prints one line: `(fn (x0 A) x0)`.

Rejected, each on its own:

```
(def loop () Prop loop)                          -- unknown name `loop`
(axiom A () Type) (axiom a () A) (check-type () (a a) A)   -- head is not a function
(axiom A () Type) (theorem t () A ...)           -- type is not a proposition
(check-type () Type Type)                        -- Type has type (sort 2)
```

## Code layout

`Pirx/Kernel/Level.lean`, `Term.lean`, `Env.lean`, `Reduce.lean`, `DefEq.lean`,
`Infer.lean` are the trusted part and must not depend on the text format, the
reader or anything else in `Pirx/`. `Pirx/Kernel/Text.lean` holds the parser,
the printer and the command runner. `Pirx/Kernel.lean` imports them.

## Clarifications added after round 1

- **Binder names in `nf`:** a binder is named by the number of binders whose
  scope it is in. A binder's type is outside that binder's scope, so
  `(fn (g (-> A A)) g)` prints `(fn (x0 (pi (x0 A) A)) x0)`.
- **Levels in `nf`:** a level with no parameters prints as a number;
  `(Type u)` prints `(sort (succ u))`; `(max u u)` and `(max u 0)` print `u`,
  `(imax u 0)` prints `0`, `(max u (succ u))` prints `(succ u)`.
- **No cumulativity:** `Prop` is not a `Type`, and a term of type `(sort 1)` is
  not accepted where `(sort 2)` is expected.
- **`check-eq` and `check-neq`:** both terms must be well typed; terms of
  different types are not equal, so `check-neq` holds for them. Running out of
  the step budget is an error for both.
- **`check-type`:** TYPE must itself be a type.
- **Propositions:** "is a proposition" uses full level equality, so a theorem
  of type `(-> (sort u) P)` with `P : Prop` is accepted.
- **Scoping:** a binder or `let` name is not in scope in its own type or value.
  `(@ c)` with no levels is valid for a constant without level parameters.
- **Literals:** `Nat` and `String` must have no level parameters.
- **Limits**, all reported as ordinary errors: nesting 10,000, level numerals
  1,000, a step budget of about 2.5 seconds per file, 12 case splits in a level
  comparison.
- `nf` lines printed before an error stay printed.

# Round 2 contract: inductive types, literals, quotients

Rules: `docs/kernel.md` sections 4 to 6. Everything from round 1 stays valid.

## New commands

| Command | Meaning |
| --- | --- |
| `(inductive NAME (LEVELS) (PARAMS) TYPE (CTOR CTYPE) ...)` | declare an inductive type |
| `(quot)` | add the quotient constants; allowed once, and only after a suitable `Eq` |
| `(type (LEVELS) TERM)` | TERM is well typed; print the normal form of its type (printed like `nf`) |

`PARAMS` is a list of binders `((x A) (y B) ...)`, possibly empty; each is in
scope in the later ones, in TYPE and in every CTYPE. TYPE is the type of the
family after its parameters: `(pi (i I) ... (sort L))`, or just a sort. Each
CTYPE is the constructor's type after the parameters; inside it the type being
declared is written applied to the parameters by name, for example `(List T)`
or `((@ List u) T)`. Zero constructors are allowed.

Constants added, all with the declaration's level parameters:

- `NAME : (pi PARAMS TYPE)`;
- each `CTOR : (pi PARAMS CTYPE)`;
- `NAME.rec`, described below.

## Checks on an inductive declaration

Each failure is an error:

1. TYPE ends in a sort after zero or more `pi` (after reduction to weak head
   normal form at each step).
2. NAME, the constructor names and `NAME.rec` are all new and distinct.
3. Each CTYPE is well typed (with NAME available as a constant) and, after its
   `pi` fields, ends in NAME applied to exactly the parameters, in order,
   followed by one index term per index of TYPE.
4. NAME does not occur in those index terms.
5. Strict positivity: a field's type either does not mention NAME, or has the
   form `(pi (y B) ... (NAME params indices))` where NAME does not occur in any
   `B` or in the indices (a "recursive field"). Any other occurrence is an
   error; this rejects NAME on the left of an arrow and NAME inside another
   type's arguments (nested types are out of scope for M1).
6. Universes: with TYPE ending in `(sort L)`, when `L` is not `0` for every
   value of the level parameters, each field's sort `(sort K)` must satisfy
   `K ≤ L`. When `L` is `0` there is no such condition. A level that is `0`
   for some parameter values and not others is an error.

## The recursor

For a type with parameters `ps`, indices `is` and result sort `(sort L)`:

```
NAME.rec : (pi ps)
           (pi (motive (pi is (-> (NAME ps is) (sort M)))))
           (pi minor_1) ... (pi minor_k)        one per constructor, in order
           (pi is) (pi (t (NAME ps is)))
           (motive is t)
```

- **Level parameters.** If the type eliminates into every universe, `NAME.rec`
  has one extra level parameter for `M`, placed **first**: `(@ Nat.rec v)`,
  `(@ List.rec v u)`. Otherwise `M` is `0` and there is no extra parameter.
- **Which types eliminate into every universe.** Every type whose `L` is not
  `0`. A type in `Prop` does only when it has no constructor, or exactly one
  constructor each of whose fields either has a type that is a proposition or
  is, as a variable, one of the index terms of the constructor's result.
- **Minor premise** for a constructor `C` with fields `fs` and result indices
  `js`: `(pi fs) (pi ihs) (motive js (C ps fs))`, where there is one induction
  hypothesis per recursive field, in field order, after all the fields. For a
  recursive field `f : (pi ys (NAME ps ks))` the hypothesis is
  `(pi ys (motive ks (f ys)))`.
- **ι.** `NAME.rec ps motive minors js (C ps' fs)` reduces to
  `minor_C fs ihs`, where the hypothesis for a recursive field `f` is
  `(fn ys (NAME.rec ps motive minors ks (f ys)))`. The major premise is first
  reduced to weak head normal form. Extra arguments after the major premise
  are applied to the result.
- **K-like reduction.** For a type in `Prop` with one constructor that has no
  fields (such as `Eq`), the recursor also reduces when the major premise is
  not a constructor application, provided the type of the major premise is `≡`
  to the type of the constructor applied to the parameters.

## Record η

A type is record-like when it has one constructor, no indices and no recursive
field.

- `C ps a_1 ... a_k ≡ t` holds when `t` has the record type and each `a_i` is
  `≡` to field `i` of `t`. Field `i` of `t` is the recursor applied to `t` with
  the minor premise that returns the `i`-th field (its motive uses the earlier
  fields of `t` when the field type depends on them).
- Two terms of a record-like type with no fields are always `≡`.

**Change to `docs/kernel.md` section 4:** the sentence "for a record-η type the
recursor reduces on any major premise" is dropped. Without primitive
projections it cannot be implemented: the fields of a variable `t` are
themselves recursor applications on `t`, so the rule would unfold forever. A
recursor applied to a variable of record type stays stuck.

## Literals

- A number has type `Nat`. If `Nat` is an inductive type with exactly the
  constructors `Nat.zero : Nat` and `Nat.succ : (-> Nat Nat)`, in that order,
  then `0 ≡ Nat.zero`, `n+1 ≡ (Nat.succ n)` for the literal `n`, and the
  recursor reduces on a literal major premise. Large literals must not be
  expanded eagerly: `(check-eq () 1000000 1000000)` and comparing `1000000`
  with `(Nat.succ 999999)` are immediate.
- **Arithmetic.** When both arguments are literals after reduction to weak
  head normal form, an application of one of the following constants computes
  directly, whatever kind of declaration the constant is, provided its type is
  `≡` to the one shown:
  `Nat.add`, `Nat.sub` (truncated at 0), `Nat.mul`, `Nat.div` (by 0 gives 0),
  `Nat.mod` (by 0 gives the first argument), `Nat.pow`, `Nat.gcd`, `Nat.land`,
  `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, all of type
  `(-> Nat (-> Nat Nat))`; and `Nat.beq`, `Nat.ble` of type
  `(-> Nat (-> Nat Bool))`, which need `Bool` to be an inductive type with
  constructors `Bool.false` and `Bool.true`, in that order, and return those.
  `Nat.pow` with an exponent above 16,777,216 does not compute (it stays as it
  is). The kernel does not verify that a definition with one of these names
  computes the named function; `core` must define them correctly, and they are
  part of the trusted base.
- String literals stay as in round 1 (equal only when identical). Their
  unfolding into characters waits for `core`.

## Quotients

`(quot)` requires `Eq` to be an inductive type of exactly this shape:

```
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop)
  (Eq.refl ((@ Eq u) A a a)))
```

and adds, with every argument explicit:

```
Quot      (u)   : (pi (A (sort u)) (-> (-> A (-> A Prop)) (sort u)))
Quot.mk   (u)   : (pi (A (sort u)) (pi (r (-> A (-> A Prop))) (-> A ((@ Quot u) A r))))
Quot.lift (u v) : (pi (A (sort u)) (pi (r (-> A (-> A Prop))) (pi (B (sort v)) (pi (f (-> A B))
                    (-> (pi (a A) (pi (b A) (-> (r a b) ((@ Eq v) B (f a) (f b)))))
                        (-> ((@ Quot u) A r) B))))))
Quot.ind  (u)   : described below
```

`Quot.ind` in full: its fourth argument has type
`(pi (a A) (B ((@ Quot.mk u) A r a)))`, its fifth is `q : ((@ Quot u) A r)`,
and its result is `(B q)`.

Reduction: `(@ Quot.lift u v) A r B f h ((@ Quot.mk u) A r a) ≡ (f a)`, with
the major premise first reduced to weak head normal form. `Quot.ind` has no
reduction rule. `Quot.sound` and `propext` are not added by `(quot)`; a file
declares them as axioms when it wants them.

## Declarations that must be rejected

A checker that accepts any of these is unsound or outside the rules:

- a negative occurrence: `(inductive Bad () () Type (Bad.mk (-> (-> Bad False) Bad)))`;
- a non-strictly positive occurrence: field type `(-> (-> Bad A) A)`;
- a nested occurrence: field type `(List Bad)`;
- a universe that is too small: a `Type` whose constructor has a field of type
  `Type`; a `(sort u)` family with a field in `(sort (succ u))`;
- a constructor whose result is another type, or the declared type with its
  parameters changed, reordered or missing, or with the wrong number of indices;
- the declared type inside its own index terms;
- eliminating a `Prop` with two constructors (`Or`), or with one constructor
  that has a non-proof field not fixed by the indices (`Exists`), into `Type`:
  their recursors take no extra level argument and their motive must end in
  `Prop`;
- K-like reduction used on a type that has fields or lives outside `Prop`;
- record η used on a type with indices, with two constructors or with a
  recursive field;
- `(quot)` twice, or without `Eq`, or with an `Eq` of another shape;
- literal arithmetic on a constant with the right name and the wrong type.

## Corrections and clarifications after round 2

Two rules of the round 2 contract were unsound and are replaced:

- **Literal typing.** A number is typed only when `Nat` has no level
  parameters and is an axiom, an opaque constant, or the inductive type with
  constructors `Nat.zero` and `Nat.succ`; a string only when `String` is an
  axiom or an opaque constant. Otherwise the literal is an error. (With any
  constant allowed, `(def Nat () Prop False)` or an empty inductive `Nat` made
  `0` a proof of `False`.)
- **Literal arithmetic** applies to axioms, definitions, theorems and opaque
  constants of the listed names and types, never to a constructor. (A
  constructor named `Nat.add` is injective, which together with computed
  results proves `2 = 1`.) The constants must have no level parameters.

Clarifications:

- Positivity is checked after reducing each field type to weak head normal
  form at every `pi`, so an occurrence hidden behind a definition is found.
- A constructor's result must be written with syntactic `pi`s, the type's own
  level parameters and the parameter variables themselves; it is not reduced.
- `Nat.succ` applied to a literal reduces to a literal, so `nf` prints numbers
  as literals. `nf` and `type` apply ι, K, quotient and literal reductions too.
- Record η is not used for types in `Prop`; proof irrelevance covers them.
- `Quot.ind`'s third argument has type `(-> ((@ Quot u) A r) Prop)`.
- `(quot)` is an error when any of its four names is already declared.
- A recursor applied to a variable of a one-constructor type outside `Prop`
  (for example `Unit.rec` on a variable) stays stuck; Lean reduces it.
- An inductive type whose sort is `Prop` for some level values and not others,
  such as a family in `(sort u)`, is rejected. Lean accepts some of these
  (`PUnit`); they can be added later if `core` needs one.
- Limits, reported as errors: unary recursion deeper than about 20,000 steps;
  arithmetic results above 2^26 bits.
