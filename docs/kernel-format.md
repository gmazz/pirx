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
