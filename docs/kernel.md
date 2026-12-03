# Kernel rules (draft for review)

Status: decisions 1 to 6 of section 12 were approved as proposed on 2026-12-02; 7 and 8 are still open. This fills the "Kernel rules" open question of
spec section 21 for typing and definitional equality, and proposes erasure. It
follows Lean 4's kernel, as section 14 says, and lists every place where it
departs from Lean or where the spec leaves a choice. Decisions needed are
collected in the last section.

Notation: `Γ` is a local context (a list of `x : A` and `x : A := v`), `E` is
the environment of checked declarations, `a[x := v]` is substitution, and
`a ≡ b` is definitional equality.

## 1. Terms

```
level  u ::= 0 | u+1 | max u v | imax u v | ℓ            (ℓ a level parameter)

term   t ::= x                      bound or local variable
           | c.{u ...}              constant from E, with its level arguments
           | f a                    application
           | fn (x: A): b           abstraction
           | (x: A) -> B            dependent function type
           | let x: A := v; b       local definition
           | Sort u                 universe
           | n                      natural-number literal (arbitrary precision)
           | "s"                    string literal
```

`Prop` is `Sort 0` and `Type u` is `Sort (u+1)`. `imax u v` is `0` when `v` is
`0` and `max u v` otherwise; it gives `Prop` its impredicativity.

An inductive type is a declaration, not a term (the spec's table lists it among
the forms; a use of the type is a constant). There are no metavariables in
kernel terms: the elaborator must fill every hole before a term is checked.

**Departure from Lean:** no primitive projection `t.i`. A field is read with
the type's recursor. This keeps the term type at the spec's seven forms and
costs some checking speed; it can be added later without changing meaning.

## 2. Declarations

| Declaration | Content | Check |
| --- | --- | --- |
| axiom | name, level parameters, type | the type is a type |
| definition | name, level parameters, type, value | value has the type; no recursion |
| theorem | as definition | as definition, and the type is a `Prop`; the value is never unfolded |
| opaque | as definition | as definition; the value is never unfolded |
| inductive | section 5 | section 5 |
| quotient | the four constants of section 6 | built in, added once |

A declaration may use only earlier declarations, never itself. All recursion is
compiled to recursors by the elaborator before the kernel sees it: structural
recursion directly, and recursion on a decreasing measure through the
accessibility predicate `Acc`, which is an ordinary inductive type in `core`.

Surface forms that become declarations:

| Surface | Kernel declaration |
| --- | --- |
| definition, constant | definition (theorem when its type is a proposition) |
| `partial` definition | opaque constant; **its type must be shown inhabited**, otherwise a non-terminating `partial f : False` would prove anything |
| `extern` with a `reference` | definition whose value is the reference |
| `extern` without one | axiom of the stated type; `pirx trust` lists it |
| `type`, `record`, enums | inductive |
| `distinct T` | inductive with one constructor and one field of type `T` |
| `trait` | inductive with one constructor (a record of operations); an `impl` is a definition |

## 3. Typing

Levels are compared after normalization (`u ≤ v` is decidable).

```
(var)     x : A ∈ Γ   or   x : A := v ∈ Γ
          ─────────────────────────────────
          Γ ⊢ x : A

(const)   c with parameters ℓ... and type A in E
          ─────────────────────────────────
          Γ ⊢ c.{u...} : A[ℓ... := u...]

(sort)    Γ ⊢ Sort u : Sort (u+1)

(pi)      Γ ⊢ A : Sort u      Γ, x: A ⊢ B : Sort v
          ─────────────────────────────────
          Γ ⊢ (x: A) -> B : Sort (imax u v)

(fn)      Γ ⊢ A : Sort u      Γ, x: A ⊢ b : B
          ─────────────────────────────────
          Γ ⊢ fn (x: A): b : (x: A) -> B

(app)     Γ ⊢ f : (x: A) -> B      Γ ⊢ a : A
          ─────────────────────────────────
          Γ ⊢ f a : B[x := a]

(let)     Γ ⊢ A : Sort u    Γ ⊢ v : A    Γ, x: A := v ⊢ b : B
          ─────────────────────────────────
          Γ ⊢ let x: A := v; b : B[x := v]

(conv)    Γ ⊢ t : A      Γ ⊢ B : Sort u      A ≡ B
          ─────────────────────────────────
          Γ ⊢ t : B

(nat)     Γ ⊢ n : Nat            (str)   Γ ⊢ "s" : String
```

The checker is an inference algorithm: it computes the type of a term, reduces
it to weak head normal form where a rule needs a `Sort` or a function type, and
uses `≡` in (app) to compare the argument's type with `A`.

## 4. Definitional equality

`≡` is the smallest congruence, reflexive, symmetric and transitive, that
contains these rules:

| Rule | Statement |
| --- | --- |
| β | `(fn (x: A): b) a ≡ b[x := a]` |
| δ | `c.{u...} ≡ v[ℓ... := u...]` when `c` is a definition with value `v` (not a theorem, not opaque) |
| ζ | `let x: A := v; b ≡ b[x := v]`; a local `x : A := v` equals `v` |
| η | `fn (x: A): f x ≡ f` when `x` is not free in `f` |
| ι | a recursor applied to a constructor reduces (section 5) |
| quotient | `Quot.lift f h (Quot.mk r a) ≡ f a` |
| proof irrelevance | `p ≡ q` when `p : P`, `q : P` and `P : Prop` |
| record η | for a type with one constructor, no indices and no field of its own type, `C (field1 t) ... (fieldk t) ≡ t`; in particular any two values of a type with one constructor and no fields are equal |
| literals | `n` equals its unary form built from `Nat.zero` and `Nat.succ`; `Nat.add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight` applied to literals compute directly; `"s"` equals its unfolding into a list of characters |
| levels | `Sort u ≡ Sort v` when `u` and `v` are equal as levels |

Recursors also reduce on a literal major premise (`n+1` is `Nat.succ n`).
Unlike Lean, a recursor applied to a variable of a record-η type stays stuck:
without primitive projections that rule would unfold forever (see
`docs/kernel-format.md`, round 2). The recursor of a one-constructor type in `Prop` that has
indices, such as equality, reduces when the major premise's type shows the
indices agree ("K-like" reduction), as in Lean.

**Algorithm.** As in Lean: compare by weak head normal form, try the cheap
structural check first, unfold the definition with the greater height when two
different constants meet, and cache results. The algorithm is sound but, as in
Lean, not complete (definitional equality with these rules is undecidable in
corner cases); a failed check is reported as a type error, never accepted.

## 5. Inductive types

A declaration gives: level parameters, the type's name, its parameters, its
type `(indices...) -> Sort u`, and its constructors with their types.

Accepted when:

1. every constructor's type ends in the declared type applied to the parameters
   (unchanged) and to index terms;
2. **strict positivity:** in each constructor argument the declared type
   appears only as the final result of a function type, never to the left of an
   arrow and never inside another type's arguments;
3. **universes:** each constructor argument's universe is at most `u`, unless
   the type is in `Prop`.

The kernel then adds the type, its constructors and its recursor `T.rec`, with
one ι rule for each constructor, exactly as Lean generates them.

**Elimination out of `Prop`.** A type in `Prop` eliminates only into `Prop`,
unless it has no constructor, or one constructor whose arguments are all proofs
or appear in the result's indices. This lets `False`, `And`, equality and `Acc`
be used to compute while keeping proofs erasable.

**Staging.** Lean also accepts mutual and nested inductive types (it translates
nested ones to mutual ones). Proposal: M1 implements single inductive families
with parameters and indices; mutual and nested types are added when `core`
first needs one (a tree with a list of children is the usual first case).

## 6. Quotients and axioms

Built in: `Quot r`, `Quot.mk`, `Quot.lift`, `Quot.ind`, with the reduction rule
in section 4. Declared as axioms in `core`:

- `propext : (a ↔ b) -> a = b`
- `Quot.sound : r a b -> Quot.mk r a = Quot.mk r b`
- the floating-point axioms (section 8)

Function extensionality is a theorem that follows from quotients, as in Lean,
so it needs no axiom of its own.

**Departure from Lean:** no axiom of choice (`Classical.choice`), because the
spec does not list it. Consequence: no excluded middle; a test in an `if` must
be decidable, which every `bool` computation is.

## 7. Numbers, arrays and other primitives

The kernel has only two literal kinds. Everything else is `core` code that the
compiler replaces with machine operations:

| Surface | Kernel reading | Compiled as |
| --- | --- | --- |
| `nat` | the inductive `Nat`, with literals | arbitrary-precision integers (host only) |
| `i8` ... `u64` | a record holding a `Fin (2^k)`; arithmetic defined on it, wrapping | machine integers |
| `f16` ... `f64` | opaque types; operations are axioms with the properties of section 8 | machine floats |
| float literal `1.5` | `ofScientific 15 1` applied to `Nat` literals | a constant |
| `char`, `str` | a record holding a code point; `String` as a list of characters, with literals | UTF-8 strings |
| `[s] t` | `Arr s t`, a record with one field of type `s -> t` | buffers, StableHLO tensors |
| `tabulate`, index | the constructor and the field of `Arr` | never executed as written |
| `fold`, `loop` | ordinary `core` definitions by recursion on the index set and on the step bound | `stablehlo.reduce`, `while`, C loops |

So the four array primitives are ordinary definitions marked as primitives for
the compiler; the kernel treats them like any other definition, and "proofs use
the reference definitions" holds by δ. With record η, `tabulate (fn i: a[i]) ≡
a`. Making `Arr` a record rather than a plain synonym for `s -> t` keeps arrays
and functions apart in types, which the `|>` rule of spec section 6 needs.

Finite index sets are the types with an `Index` implementation (a bijection
with `Fin k`); that is a trait in `core`, not a kernel notion.

## 8. Floating point and the real-number reading

Not needed before M5 (proved lowering rules); only the shape is proposed here.

- The float types and their operations are opaque. Axioms state what IEEE 754
  fixes: each basic operation on finite inputs returns the correctly rounded
  real result, plus the rules for infinities and NaN.
- `rounded` lowering rules and the derivative theorems are stated over the real
  numbers through a translation that replaces each float type by `Real` and
  each float operation by the exact one. A `rounded` rule proves that the fast
  form and the reference have equal translations.
- This needs real numbers in `core`. Constructing them and proving the usual
  facts normally uses classical logic, which section 6 leaves out.

This part is the least settled and is listed under Decisions.

## 9. Erasure

Before code generation, a checked term is erased:

1. a term whose type is a `Sort` (a type), and a term whose type is a
   proposition (a proof), becomes the unit value `□`;
2. a function parameter of those kinds, and every level argument, is removed;
3. `Eq.rec` and other casts along a proof become the identity; `Acc.rec`
   becomes a general fixed point;
4. a constructor of a one-constructor, one-relevant-field type (`distinct`,
   `Arr`, the fixed-width integers) is removed, so the wrapper has the
   representation of its field;
5. natural-number sizes are ordinary run-time values; specialization at known
   shapes and dead-code removal delete the ones that are not used.

Theorem to state in the spec (not proved in M1): erasure preserves the value of
every closed term whose type is not a type or proposition.

## 10. Differences from Lean 4, in one place

| Topic | Lean 4 | Here |
| --- | --- | --- |
| projections | primitive `t.i` | recursor only |
| mutual and nested inductives | yes | staged after M1 |
| choice | axiom | absent |
| metadata and metavariables in terms | present | absent |
| unsafe and `implemented_by` | yes | `extern` and trust levels (spec section 17) |
| everything else in sections 3 to 6 | | the same |

## 11. Implementation steps (PLAN M1, steps 2 and 3)

1. Levels: normal form, `≤`, equality.
2. Terms with de Bruijn indices for bound variables and unique names for local
   ones; substitution, instantiation, abstraction.
3. Environment and declarations; weak head normal form (β, δ, ζ, literals).
4. Type inference and `≡` without inductives; tests on the function fragment.
5. Inductive declarations: checks, recursor generation, ι; then record η,
   proof irrelevance and the `Prop` elimination rule.
6. Quotients.
7. A small `core` kernel fixture written directly as declarations: `Nat`, `Eq`,
   `Fin`, `Arr`, `Bool`, `List`, used by the tests.

Tests: accepted and rejected declarations written by hand; known unsound
examples must be rejected (non-positive types, universe inconsistencies,
eliminating a proof of a disjunction into data).

## 12. Decisions needed

1. **Projections:** recursor only (proposed), or Lean's primitive projections.
2. **Choice:** leave it out (proposed), or add `Classical.choice` as a fourth
   axiom. It decides how proofs about real numbers are written (section 8).
3. **`partial`:** require an inhabited result type (proposed, as in Lean), or
   keep `partial` definitions out of the kernel entirely so that no proof can
   mention them.
4. **Arrays:** `Arr s t` as a one-field record over `s -> t` (proposed), or a
   plain synonym, or an opaque type with axioms.
5. **Machine numbers:** fixed-width integers defined in `core` over
   `Fin (2^k)` and floats as opaque types with axioms (proposed).
6. **Mutual and nested inductive types:** after M1 (proposed) or now.
7. **Real-number reading (section 8):** accept the outline and defer the
   details to M5, or settle it now.
8. **`extern` without a reference** counts as an axiom in `pirx trust`
   (proposed).
