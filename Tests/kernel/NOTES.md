# Kernel round 1 test corpus: notes

Written from `docs/kernel-format.md` and `docs/kernel.md` sections 1 to 4 only,
without reading the implementation. The expectations were also cross-checked
with a throwaway model checker written from the same contract (not part of the
repository); every accept file passes, every reject file fails at its last
command for the stated reason, and every golden output matches. A divergence
between the model and the real kernel therefore points at either a contract
gap listed below or a kernel bug.

Only the exit status is checked for `accept` and `reject` (see
`Tests/run_pass.sh`). The first line of each reject file names the expected
error; the other lines before the mistake are valid. Most files start with a
shared 8-line prelude (`A a b f h P p q`: a type, two inhabitants, a function,
a binary function, a proposition, two proofs).

## Groups (file name prefixes)

golden (22): `nf_*`. Beta, delta (also polymorphic and inside types), zeta,
no eta, theorems/opaque/axioms not unfolded, binder renaming by depth,
shadowing, capture-avoiding substitution, reduction inside binder types,
flat application printing, pi printing, sorts and level printing, constants
with levels, literals, Church numerals and booleans applied to axioms,
dependent types, and the contract's example file.

accept (66):
- `syn_*`: comments, only-comments file, names, string escapes, sort forms,
  `->` vs `pi`, binder shadowing and scope, level forms, several commands on a
  line, `(@ c)` with no levels, whitespace.
- `lvl_*`: level equalities, inequalities, non-equalities, `check-level-nle`.
- `ty_*`: each typing rule (sort, pi universes incl. impredicative Prop and
  `(pi (T (sort u)) ...)`, fn, app, dependent app, conv through delta, let,
  let whose body needs the let value, reduction of a binder type to a Sort or
  of a head type to a pi, level arguments compared as levels).
- `decl_*`: level-polymorphic definitions and instantiation with `@`,
  polymorphic axioms and theorems, theorems with a type reached through a
  definition, opaque, unused level parameters.
- `eq_*`: beta, delta, zeta, eta (both directions, double, under a binder),
  proof irrelevance (plain, functions, through a definition, under an
  application, theorem vs. proof), sort and constant level equality, literals.
- `neq_*`: axioms of a Type, opaque, definition vs axiom, sorts, types,
  eta not applicable, applications, literals.
- `dep_*`: composition, Leibniz equality with `refl`, dependent eta, Church
  numerals and booleans checked by `check-eq`/`check-neq`.
- `lit_*`: literals typed by declared `Nat` and `String`.

reject (88), each with one mistake placed last:
- `mal_*` malformed input and unknown command; `res_*` reserved words as
  declaration, binder and let names; `name_*` unknown names, self reference,
  forward reference, scope; `dup_*` duplicate declarations and level
  parameters; `lname_*` level name not a parameter; `lcount_*` wrong number of
  level arguments;
- `app_*` head not a function; `arg_*` argument type mismatches (including
  one that differs only in a universe level, and no cumulativity);
  `btype_*` binder, pi, let and declaration types that are not types;
  `vmis_*` value/type mismatches for def, theorem, opaque, let; `thm_*`
  theorem type not a proposition; `lit_*` missing `Nat`/`String`, wrong type,
  no arithmetic;
- `ck_*` every kind of failed `check-` command and `nf` of an ill-typed term;
  `ty_*` failed `check-type` (universe of pi, Type : Type, impredicativity,
  no cumulativity); `us_*` unsoundness probes (ill-typed terms hidden under
  binders, in unused let values, unused arguments, unused binder types;
  Type-in-Type through a definition; proofs of different propositions;
  eta misapplied; opaque not unfolded; Church arithmetic that is wrong).

The step budget error is not tested.

## Contract gaps and the readings assumed

1. Binder names inside binder types. "Renamed by depth" is read as: a binder
   is named `x` followed by the number of binders enclosing it, and the type
   of a binder is printed at the depth of the binder itself. So
   `(nf () (fn (g (-> A A)) g))` prints `(fn (x0 (pi (x0 A) A)) x0)`: the pi in
   the binder type and the fn binder are both at depth 0. A counter-style
   renaming would print `x1` for the inner pi. Affects
   `golden/nf_binder_in_binder_type`. Every other golden avoids a binder
   inside a binder type (they use Church numerals applied to arguments, so no
   such binder is printed).
2. Level printing "after simplification" is vague. Goldens rely on: a closed
   level prints as a number (`(max 1 2)` prints `2`, `(imax 2 0)` prints `0`);
   `u` and `(succ u)` print as written; `(Type u)` prints `(sort (succ u))`.
   `golden/nf_level_simplify` additionally assumes `(max u u)`, `(max u 0)`
   print as `u` and `(imax u 0)` as `0`. Goldens avoid `max`/`imax` of two
   different parameters (the argument order is unspecified).
3. `(@ c)` with zero level arguments for a constant with zero parameters is
   assumed valid (`accept/syn_at_zero_args`).
4. No cumulativity. `conv` uses `≡` only, so `P : Prop` does not have type
   `Type`, `A : Type` does not have type `(sort 2)`, and an argument of type
   `Type` is not accepted where `(sort 2)` is expected. Affects
   `reject/ty_prop_not_type`, `ty_type_not_sort2`, `arg_no_cumulativity`,
   `vmis_sort_no_cumul`. Also `CNat := (pi (X Type) ...)` has type `(Type 1)`;
   the Church preludes declare it so.
5. `check-neq` and `check-eq` on terms of different types: the contract says
   both sides are well typed and (not) `≡`, not that their types agree. The
   tests assume `check-neq` succeeds when the types differ (`neq_types`,
   `neq_sorts`, `decl_unused_levels`: `Prop` vs `Type`, `A` vs `P`, `c2.{0,1}`
   vs `c2.{1,0}` are the same type here but `sort u` vs `sort v` are not), and
   `check-eq` of proofs of different propositions fails
   (`reject/us_irrel_different_props`, `us_irrel_refl_different_types`).
6. Level comparison is assumed complete ("equal for every value of the
   parameters"), including `imax u (max v w) = max (imax u v) (imax u w)`,
   `imax u (imax v w) = imax (max u v) w`, and the non-law
   `imax (imax u v) w ≠ imax u (imax v w)`. Affects `accept/lvl_imax_laws`,
   `lvl_neq_holds`, `lvl_le_holds`, `lvl_nle_holds`.
7. A `theorem` type is a proposition when its type's type reduces to
   `Sort 0` after level normalization: `(-> (sort u) P)` has sort
   `imax (succ u) 0 = 0` (`accept/decl_theorem_poly`). A type that is a
   definition of sort `Prop` is accepted (`accept/decl_theorem`).
8. Scope: a binder is not in scope in its own type, and a `let` name is not
   in scope in its own type or value (`reject/name_binder_in_own_type`,
   `name_let_value_self`; `accept/syn_binder_scope_type` where `(fn (A A) A)`
   uses the constant `A` as the binder type).
9. A file with only comments is accepted and prints nothing
   (`accept/syn_only_comments`).
10. Names that start with a digit: `1x` is assumed malformed whether it lexes
    as one bad token or as `1` then `x` (`reject/mal_digit_name`). `W#` style
    characters were dropped from the corpus for lack of a contract statement.
11. Error positions and message texts are not checked, only exit status 1.
    Reject comments name the error in the contract's words.
12. Proof irrelevance for `check-eq t p` where `t` is a theorem uses
    irrelevance, not unfolding (theorems are never unfolded); see
    `accept/eq_irrel_under_app`.

## Cases left out as uncertain

- A reserved word as a level parameter name (`(axiom A (max) Type)`).
- `(Prop A)`, `(Type A)` as applications or malformed (replaced by
  `((sort 0) A)` in `reject/app_head_sort`).
- Names starting with `.` or `'`, non-ASCII letters, CRLF line ends, an
  entirely empty file.
- A constant and a level parameter with the same name; a level parameter
  named like a constant used as a term.
- `Nat` or `String` declared as a def, with level parameters, or with a type
  other than `Type`.
- `nf` printing of string literals containing escapes or quotes.
- Normal forms whose printing depends on the order of `max`/`imax` operands.
- Equality that needs unfolding the greater-height definition first (a
  performance matter, not decidable by exit status).
- Anything that depends on the step budget.
