# Round 3 test corpus: questions, gaps and chosen readings

Written from `docs/elab.md` (round 3 contract) alone. Run: `Tests/run_pass.sh` derives the directory from the pass name, so to run
this corpus use a copy of the script with `ROOT="Tests/elab-r3"` and
`PASS=elab` (or symlink `Tests/elab-r3` under a temporary name). Same judging
rules as `Tests/elab`.
Generators: `scratch/tester-elab/gen_values.py` (value tables, computed with a
Python model: truncating division, remainder with the sign of the dividend,
wrap into range, nat subtraction stopping at 0, `a / 0 = 0`, `a % 0 = a`) and
`scratch/tester-elab/gen_hand.py` (everything else).

## Questions and readings

1. **`not` against comparisons.** The spec table puts unary `-` and `not` at
   level 5 (above `<`), but the reader (`pirx read`) gives `not x < y` as
   `(not (< x y))`. Reading chosen: follow the reader; `not x < y` is accepted
   as the negation of the comparison. Cases: `prec_not_with_comparison`
   (accept), `prec_not_on_int` (reject, rejects under either reading).
2. **`fn x: x + 1` on its own.** The contract says `fn x y: x + y` cannot be
   inferred, and that literal defaults apply after the search. With a literal
   in the body the default `i64` fixes `x`. Reading chosen: accept.
   Cases: `type_fn_literal_gives_default` (accept; the one I am least sure of).
   `fn x: -x`, `fn x y: x < y`, `fn x y: x == y`, `fn x y: x % y` have no
   literal and are rejected (`type_cannot_infer_fn_*`).
3. **Literals that fit but whose result wraps.** `z : u8 := 200 + 100`: each
   literal is in range, the result wraps to 44. The contract only range-checks
   literals, so I read it as accepted with value 44 (as `x + 300` is rejected
   because `300` itself does not fit). Same for an untyped constant used at a
   small type (`untyped_wraps_inside_range`, `100 + 100` is 200 at `u8` and
   -56 at `i8`). Cases: `type_from_expected_constant`,
   `ops_literal_wrap_not_checked_per_operation`, `untyped_wraps_inside_range`,
   `untyped_block_binding_values`, `type_from_tuple_expected`,
   `type_from_record_field`, `type_from_later_use_compare_left`.
4. **Body copied at the use.** "Every use behaves as if the body were written
   there": so `r := 7 % 3` used at `f32` is the float `%` error, and `m := -2`
   at `u8` or `nat` is the literal error, `-two` at `u8` is the unary-minus
   error, `k := 300 - 100` at `u8` is the literal error. Cases
   `untyped_reject_*`.
5. **Which bodies are untyped.** A body with a call, a comparison, a string
   operation or a variable is not untyped (`untyped_reject_with_call`,
   `_with_comparison`, `_block_with_variable`). `^` in a body is not supported
   (`untyped_reject_pow`).
6. **`!=`, `>`, `>=` computing.** `(true != false) = true` by `refl` needs
   `not` and `eq_bool` to compute on literals. The contract promises
   `(3 < 5) = true` and `(2 + 3 == 5) = true` only. Cases
   `ops_bool_equality`, `ops_cmp_*` (which use `!= > >=` on literals-valued
   constants), `prec_comparison_below_arith`. If `not` does not compute these
   fail for the right reason: report it.
7. **`and` / `or` / `not` computing.** `prec_and_or`, `prec_not_with_comparison`,
   `prec_comparison_in_if_and` need `and`, `or`, `not` to compute by `refl` on
   `true`/`false`. Round 1 only tests their typing.
8. **Variables.** The contract promises nothing for `x + 0 = x`,
   `x * 1 = x` and similar with variables; no case depends on them either way.
   The identities with variables are only the ones listed (`id_*`), applied to
   all 9 integer types, the 3 float types, `str` and `bool`. `id_reject_*`
   states equalities that cannot hold for variables (flip, swap, wrong prim).
9. **`==` on `()`.** `()` is the unit tuple, so I read it as outside the
   operator list (`ops_reject_eq_on_unit`, `ops_reject_ne_on_unit`,
   `form_op_unit_equality`).
10. **Distinct types.** Any operator directly on a distinct value is rejected,
    including `-m`; arithmetic goes through `cast`
    (`ops_distinct_after_cast_back_ok`, `ops_reject_*_on_distinct*`).
11. **Named argument with an operator.** `f 4 y:=2 + 3` is read as
    `(f 4 y:=2) + 3` (a named argument takes one term), value 11 when
    `f x y := x * y`; `y:=(2 + 3)` gives 20. Case `form_named_arg_parenthesized`.
12. **Holes.** `(-_)` is read as `fn x: -x` (the reader gives `(paren (neg _))`).
    Holes are only used in definition bodies, never in theorem statements.
    Cases `form_hole_*`.
13. **Line continuation.** A line starting with `+` or `*` continues the
    previous row (`prec_line_start_*_continues`); a line starting with `-` does
    not, so it is a bare expression row, which is "not supported yet"
    (`prec_line_start_minus_is_new_row`, reject).
14. **Parse errors are status 1.** Chained comparisons (`1 < 2 < 3`,
    `a == b == c`) and `3 < 5 = true` are reader errors. I assume `pirx elab`
    exits 1 on them (as the current `pirx-stable` does).
    Cases `prec_chained_*`, `prec_eq_around_*_no_parens`.
15. **`-x` at `MIN`.** `-MIN = MIN` and `MIN / -1 = MIN`, `MIN % -1 = 0`, also
    through the operator forms and through unary minus binding tighter than
    `/` and `%` (`prec_unary_minus_binds_tighter_than_div`: with `m = -128 : i8`,
    `-m / 2 = -64`, not 64).
16. **Float `Real` and `f32` `<=`.** `le_T` for floats is new; `ops_all_{f32,f64,Real}`
    and `prim_float_neg_le_types` use it. `>=` on floats is a flipped `le`
    (`id_variables_f32`...).
17. **`prim` names.** Anything not in the table is an error: `prim.neg_u8`,
    `prim.neg_nat`, `prim.mod_f32`, `prim.lt_bool`, `prim.show_str`, `prim.ne_i64`,
    `prim.gt_i64`, `prim.ge_i64`. I read "not in the table" literally
    (`prim_reject_*`). `show_T` exists for 13 types (`prim_show_types`).
18. **Float and string `refl`.** Everything with a float or string function
    applied to literals is rejected by `refl` (`prim_refl_*`), also
    `(x <= x) = true` on a float variable. Equalities between identical
    expressions on both sides are accepted (`prim_refl_identical_sides_*`), and
    `1.5 + 2.5 = 2.5 + 1.5` is rejected.
19. **Default of `1 + 2.5` and of float sums.** `Real`, not `f32`/`f64`, and
    the mixed sum is not an `i64`. Observed through typed results
    (`type_default_*`). `1 + 2.5` at `f32` (as `x + (1 + 2.5)` with `x: f32`) is
    accepted.
20. **Kernel budget.** `form_fact` uses `fact 10`, `form_pow2_nat` uses
    `pow2 20`: small enough not to meet "too large for the kernel" (status 1
    in that case, which would fail an accept case).
21. **Wrong values in reject cases.** Each value file has a twin
    `ops_reject_wrong_*` whose single theorem has the right value plus one
    (wrapped into range), or the flipped bool. If an implementation proves a
    wrong value the corresponding reject file fails.
22. **Match on an operator result.** `match x % 2:` and `match x < 3:` with
    number / bool patterns (`form_match_subject_is_*`). Round 2 limits
    recursion subjects, not ordinary matches, so I read them as accepted.
23. **Pattern forms.** `1 + 1`, `2 * k`, `k - 1` and `k + 1` on an `i64` are
    not patterns (`form_match_pattern_*`, `form_match_plus_pattern_on_i64`);
    `k + 1` on `nat` is still the round 2 pattern even with operators in the
    arm (`form_pred_nat`).
24. **Warnings.** Five `warn` cases with operators in the arms (unreachable
    arm after a catch-all, repeated literal, `j + 1` after `k + 1`, a bool
    arm after a wildcard on a comparison subject, a literal after a variable
    arm on `nat`).

## Layout of the corpus

- `ops_<op>_<kind>_<T>` : value tables by `refl` for each of the 9 integer
  types (`add/sub/mul` wrap or exact, `div_sign`, `mod_sign`, `neg`, `cmp`),
  with `ops_reject_wrong_*` twins.
- `ops_all_<T>` : every operator on every type of its list, with result types.
- `ops_reject_<op>_on_<type>`, `ops_reject_mixed_*`, `ops_reject_literal_*`.
- `type_*` : how the operand type is found; defaults; cannot infer.
- `prec_*` : precedence, associativity, spacing of `-`, line continuation.
- `id_*` : operator = prim function for variables (and `id_reject_*`).
- `prim_*` : the new `prim` functions: types, values, wrong arity/type, `refl`
  on non-computing functions.
- `untyped_*` : untyped constants.
- `form_*` : operators inside forms of rounds 1 and 2.
- `unsup_*` : forms that stay unsupported. `contract_reject_*` : the rows of
  the contract's reject table, one each. `warn/` : warnings.

## Triage by the lead (2026-12-04)

First run against the implementation: 665 of 666 passed. The one failure
(`ops_reject_mod_on_float_literals_default`: `bad := 1.5 % 2.5` on its own)
was a gap in the contract; the rule "an untyped constant that nothing uses is
checked at its default type" was added and the case passes. The questions
above are answered in `docs/elab.md`, "Clarifications added after round 3".
Cases named `lead_*` were added by the lead.
