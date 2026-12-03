# Kernel round 2 test corpus: notes

Written from `docs/kernel-format.md` (round 2 contract) and `docs/kernel.md`
sections 4 to 6 only, without reading the implementation. Cases live in
`golden2/` (17), `accept2/` (109) and `reject2/` (66), with the conventions of
round 1 (`.pk` files; golden has a `.tree` with the exact standard output;
reject files start with `-- error: ...`, contain one mistake and put it last).

How the cases were checked: the files were produced by a throwaway generator
(not in the repository) that holds each standard type as data, derives every
recursor type twice (by hand, and by a generic implementation of the contract's
recursor rule) and compares the two with the round 1 kernel. Then each file was
translated into round 1 (every `inductive` became axioms for the type, its
constructors and `NAME.rec` with the derived type; `check-eq` became two `nf`
commands, `type` became `nf` of the derived type) and run through the round 1
binary, so that every term in every file is well typed, and every reject file
is valid up to its last command. The `type` goldens take their expected output
from the round 1 printer applied to the hand-derived type. What this cannot
check is every reduction (iota, K, eta, literals, quotients): those
expectations were derived by hand, twice. Two accept files use literal-vs-
constructor conversions or iota inside type checking and could not be run
through round 1 at all: `iota_vec_head`, `lit_in_index`.

Many files reuse the names `A a b c P Q p q` for axioms and also as parameter,
field and binder names inside declarations (`Eq` has a parameter `A`, `Prod`
fields `a` and `b`). This relies on the round 1 rule that a binder hides a
constant of the same name; it is deliberate but is a possible source of an
unrelated failure.

The count is above the requested range (192 against about 170) because the
list of required items is long; the arithmetic cases are already merged into
six files.

## Groups

golden2 (17)
- `type_*` (11): the exact types of constants, via the `type` command: `Nat`,
  `Nat.rec` (level 1 and a parameter), `List` with `.nil`, `.cons`, `.rec`
  (extra level first), `Eq` with `.refl`, `.rec`, `Vec` (index), `Or.rec` and
  `Exists.rec` (no extra level), `Acc.rec`, `Tree.rec` (function-typed
  recursive field), and `Quot`, `Quot.mk`, `Quot.lift`.
- `nf_*` (6): Bool functions and a stuck `Bool.rec`; `Nat.rec` stuck on a
  variable and one step on `(Nat.succ n)`; `List` append; all literal
  arithmetic operations with edge cases and a stuck application; arithmetic on
  numbers beyond 64 bits; K-like reduction and the stuck cast; the lambda that
  iota builds for a function-typed recursive field; `Quot.lift` reducing and
  stuck, `Quot.ind` never reducing.

accept2 (109)
- `ind_*` (16): for each standard type (`False True Unit Bool Nat Prod Sigma And
  Or Exists Eq List Option Vec Acc Tree`) a `check-type` of the type former,
  every constructor and the recursor against the full type, plus a few uses.
- `syn_ind_*`, `prop_*`, `univ_*`, `lvl_*`: declaration forms (no parameters,
  dependent parameters, TYPE reaching its sort only by delta, zero constructors
  with parameters, two indices, an unused level parameter); the Prop
  elimination rule (field in Type gives no extra level, a field fixed by an
  index, proof fields including a pi into Prop, two constructors, a recursive
  proof field); allowed universe cases; order of the recursor's level
  parameters (`List.rec`, `Prod.rec`, `Eq.rec`, instances with level
  expressions).
- `iota_*`: Bool, Nat addition and multiplication by `Nat.rec`, recursor on
  literals (also a huge one), stuck recursors, List append and length, Option,
  Prod, Sigma (dependent motive), Vec head (motive computed by `Nat.rec`), Tree
  with a function-typed recursive field (concrete and generic), Acc, Eq.refl,
  extra arguments after the major premise, major premise needing reduction.
- `elim_*`: large elimination (`False`, `And`, `Eq`, `Acc` into Prop and
  larger sorts) and `Or`, `Exists` into Prop.
- `k_*`: K-like reduction on `Eq` (axiom proof, index equal up to delta, under
  a binder), on `True` and on a user type with a parameter; and where it does
  not apply (other index, `And`, `Unit`).
- `eta_*`: record eta for `Prod` and dependent `Sigma`, unit-like equality
  (also with levels), and non-holding cases (swapped fields, two constructors,
  index, recursive field).
- `lit_*`: literals against constructors, large literals, recursor on huge
  literals, literals when `Nat` has three constructors, swapped constructors,
  or is an axiom.
- `arith_*`: each listed operation with edge cases (grouped in five files, plus
  `Nat.beq`/`Nat.ble`), nesting, definitions by recursor agreeing with direct
  computation, opaque constants, types equal up to delta, wrong-typed
  constants not computing, `Bool` in the wrong order or an axiom, the `pow`
  exponent limit.
- `quot_*`: the four constant types, `Quot.lift` reduction (also with extra
  arguments, major premise needing reduction, stuck on a variable), `Quot.sound`
  declared by the file.

reject2 (66): the contract's list (negative, non-strictly positive, nested,
two universe cases, wrong constructor results, type inside its own index,
`Or`/`Exists` into Type, K-like on a type with fields or outside Prop, record
eta with an index, two constructors or a recursive field, `(quot)` twice or
without `Eq` or with another `Eq`, arithmetic with a wrong-typed constant);
each of the six checks violated (`c1_*`, `c2_*`, `c3_*`, `index_mentions_type`,
`neg_*`/`nested_*`/`nonstrict_*`/`pos_*`, `universe_*`); and probes: negative
occurrence under a pi, occurrence in a recursive field's domain or index,
result level 0 for some parameter values (also without fields, and `PProd`),
a field exceeding the type's universe only for some parameter values, a
function-typed field in a larger universe, `(@ Or.rec 1)`, bare and over-
applied level lists on recursors, duplicate constructors, constructor named like
the type or like a recursor, the recursor mentioned inside the declaration,
a recursor with swapped minors or a missing induction hypothesis, a claimed
recursor type without the hypothesis or with the levels in the other order,
wrong iota, literal and arithmetic edge cases.

## Contract gaps and the readings assumed

1. **`Quot.ind` third argument.** The contract gives the fourth and fifth
   arguments and the result but not the type of the third (`B`). Assumed
   `(-> ((@ Quot u) A r) Prop)` as in Lean. Affects `accept2/quot_ind_type`,
   `golden2/nf_quot`.
2. **Printing of Nat values by `nf`.** Whether the result of `Nat.succ` on a
   literal, or of a recursor reducing on a literal, is printed as a literal or as
   `(Nat.succ ...)`/`Nat.zero` is not specified. No golden prints a `Nat`
   obtained by reduction; goldens print `Bool` constructors, literal arithmetic
   results, or terms over axioms.
3. **Whnf of `(Nat.succ 1)` as an argument of literal arithmetic.** The
   contract says "both arguments are literals after reduction to weak head
   normal form"; it does not say whether `Nat.succ 1` becomes the literal 2.
   Not tested (all arithmetic arguments are literals, definitions unfolding to
   literals, `let`, beta, or results of other arithmetic).
4. **Arithmetic when `Nat` is not an inductive.** The contract does not say
   whether `Nat.add 2 3` computes then. Not tested. (`arith_beq_*` test the
   `Bool` conditions only, with `Nat` inductive.)
5. **Level arguments of the declared type inside its own constructors.** The
   contract says "applied to the parameters"; whether `(@ L 0)` inside the
   constructors of `L` with parameter `u` is a different type (rejected) or
   the same is not stated. Not tested. Constructors always use the
   declaration's own level parameters, written `(@ NAME u ...)`.
6. **What is in scope inside a constructor type.** The contract says "with NAME
   available as a constant". Earlier constructors of the same declaration are
   assumed not available; not tested. `NAME.rec` unavailable is tested
   (`reject2/c3_refers_to_own_rec`) as an unknown name.
7. **Positivity up to reduction.** A field type like `(Id Bad)` with `Id` a
   definition that unfolds to its argument: the contract's form is syntactic
   but check 1 mentions weak head normal form. Not tested.
8. **Constructor result up to reduction.** A constructor whose type ends in an
   alias definition of `NAME ps`: not tested.
9. **Large-elimination rule on level-dependent field types.** "A field whose
   type is a proposition" is read as: its type has type `Prop` for every
   value of the level parameters. `Exists` (field `w : A` with `A : sort u`) is
   therefore small-eliminating (`ind_exists`), a field of type `Type` makes a
   Prop small-eliminating (`prop_big_field_small_elim`), a pi into a `Prop`
   counts as a proof (`prop_proof_fields_large_elim`).
10. **Recursive fields and the universe check.** Recursive fields are assumed to
    be checked like other fields (their sort must be at most `L`); every
    accepted type here satisfies it, so no accept case depends on a recursive
    field being exempt.
11. **TYPE is `Prop` under a pi, a type with level `imax u 0`, etc.** "Zero for
    every value" is read as level equality with 0. Only `0`, `(sort u)`,
    `(sort (max u v))` and `(Type _)` forms are used.
12. **`(quot)` with a name already used.** A file with an axiom `Quot` makes
    `(quot)` an error (`reject2/quot_name_taken`), by the round 1 rule that a
    name is declared once. The contract does not list this.
13. **Shape of `Eq` for `(quot)`.** "Exactly this shape" is read up to names of
    bound variables only; rejected shapes tested: axiom, definition, an extra
    constructor, a version with two indices, a monomorphic version. Not tested
    (and left open): a renamed level parameter, a renamed constructor, the same
    shape declared with `->` versus `pi` in the type.
14. **K-like reduction for types in Type and Lean's structure eta in the
    recursor.** The contract drops "the recursor reduces on any major premise"
    for record types and restricts K-like to Prop. So `Unit.rec` on a variable
    of `Unit` is stuck (`accept2/k_not_for_type_level_unit`,
    `reject2/k_like_outside_prop`). This differs from Lean and is the most likely
    place for a disagreement.
15. **Direct arithmetic takes precedence over unfolding.** For a definition
    named `Nat.add` of the right type but with other behavior, the literal rule
    applies (`arith_def_wrong_semantics_still_direct`, `arith_opaque`), by "whatever
    kind of declaration the constant is" and "does not verify". A constant of a
    different type (not `≡` after delta) does not compute and unfolds normally
    (`arith_wrong_*`).
16. **Failed `check-eq` between terms of different types.** `reject2/arith_wrong_type`
    fails because the two sides have different types as well as because the
    constant does not compute; the discriminating positive tests are in
    `accept2/arith_wrong_*` (where the unfolded value is checked).
17. **`check-type` argument TYPE.** Rec types are written with `->` for
    non-dependent binders and `pi` for others; equality is up to `≡`, so this
    does not matter.
18. **`type` of a constant with levels.** `(type () (@ Nat.rec 1))` is assumed
    to print the type with the levels substituted (`(sort 1)`), and
    `(type (w) (@ Nat.rec w))` with `(sort w)`. Binder names follow the round 1
    depth rule, including binder types (`(pi (x2 (pi (x2 Nat) ...` as in
    `golden2/type_nat_rec`).
19. **Unit-like equality for terms under a binder and through `check-eq` of
    functions** (`eta_unit_like`) relies on the equality being tried on the
    bodies, as for round 1 eta.
20. **Dependent record eta** (`eta_sigma_dependent`) is tested with a second
    projection whose motive is `(fn (x S) (Bf (sfst x)))`, the form in the
    contract's "motive uses the earlier fields". A kernel that builds the
    second field with a different but equal motive should still agree.

## Cases left out as uncertain

- Literal arithmetic with a `Nat.succ` argument (gap 3), with `Nat` an axiom
  (gap 4), and the printed form of `Nat` results (gap 2).
- `nf` of a record-eta expansion (`(fn (p ...) (mk (fst p) (snd p)))`): the
  round 1 rule "eta is not applied" was assumed to cover record eta, but the
  printed projections are long and the statement is indirect.
- Two terms of `Prod Unit Unit` (η plus unit-like in sequence).
- Nested occurrences through a definition (gap 7); constructors using earlier
  constructors (gap 6); level instance of the type inside its constructors
  (gap 5); `(quot)` with a renamed `Eq` (gap 13).
- Positivity of a field of the form `(pi (y B) (NAME ...))` where a recursive
  field under a pi has `NAME` also in an earlier binder of the same pi
  (covered by `pos_in_pi_domain`), and where the pi's binder type is a
  definition unfolding to `NAME`.
- K-like reduction when the major premise is a constructor of a different type
  family instance, or when the parameters differ only by delta.
- Deep recursion limits (nesting 10,000), step budget, and performance of
  recursors on very large literals through the induction hypothesis.
- Mutual and nested declarations other than the rejected nested cases.
