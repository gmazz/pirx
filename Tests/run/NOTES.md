# Notes on the `pirx run` test corpus (Tests/run)

Written from `docs/run.md`, `docs/elab.md` (rounds 1 to 3) and the spec sections 2 and 3 only.
No case was run: every expected output comes from the generator scripts in
`scratch/tester-run/` (`gen.py` and `g_*.py`), which model the values in Python
(wrapping integers, truncating division, IEEE binary32/binary64 with
round-to-nearest-even computed with exact fractions, shortest digits, the print
format of the contract). Syntax of every case was checked with `pirx-stable read`;
the cases that use no round 3 feature (about 260) were also accepted by
`pirx-stable elab`. The cases that use operators or the new `prim` functions could
not be elaborated by the old binary, so their typing is checked by hand only.

## Questions, gaps and the reading chosen

1. **`main` of type `Type` or of a proposition.** The table prints `<type>` and
   `<proof>`, but a `main` of such a type is odd. Cases `print_type_value`
   (`main : Type := i64`) and `print_proof_value` (`main : 2 = 2 := refl`) assume
   that `pirx run` accepts them and prints `<type>` / `<proof>`. UNCERTAIN.
2. **Distinct type over `str` at top level.** "A `main` of type `str` prints raw";
   "a distinct type prints as the value it was made from". Is a `main` of a
   distinct type over `str` raw or quoted? No case (only
   `print_distinct_str_in_tuple_quoted`, where quoting is certain).
3. **Parentheses for a distinct value.** `print_distinct_over_union_in_constructor`
   (`Some (cast D (Some 1))` where `D := distinct (Option i64)`) expects
   `Some (Some 1)`: the distinct value is "as the value it was made from", so it
   is a constructor with a field and gets parentheses. UNCERTAIN. The
   negative-number rule on a distinct float (`print_distinct_negative_in_constructor`,
   `Some (-2.5)`) relies on the same reading.
4. **`-0.0` as a literal.** Is `main : f64 := -0.0` (`(neg 0.0)`) the negative
   zero or `0.0`? Not tested. `-0.0` is produced only by IEEE negation of a
   variable (`negz 0.0`) or by `0.0 * -1.0`.
5. **Largest finite `f32` literal.** `elab.md` says the decimal written is compared
   with the maximum with no rounding, so `3.4028235e38` (above the exact maximum
   3.40282346638...e38 although it prints that way) is an error:
   `reject_float_literal_just_above_f32_max_decimal`. The accept case uses
   `3.4028234e38`, which prints `3.4028235e38`.
6. **`main` with a unit parameter** (`main () := 1`) is not tested; the contract
   says "no parameters" and the elab doc treats `()` as a parameter of type unit.
   `main (x: i64 := 3)` (a default) and `main {n: nat}` (implicit) are tested as
   status 1 (`reject_main_with_default_parameter`, `reject_main_brace_parameter`).
7. **Syntax errors.** `run.md` says status 1 for "anything `pirx elab` reports with
   status 1". The reader errors (unbalanced parenthesis, tab, unknown escape,
   missing body, chained comparison) are assumed to be status 1 like the other
   elab errors: `reject_syntax_*`, `reject_op_compare_chain`.
8. **Argument evaluation order** (left to right) and "a `match` evaluates its
   subject once" are not observable without effects; no case.
9. **Defaults.** The contract does not say when a default value is evaluated. Only
   the safe direction is tested: `order_default_argument_not_needed` (default
   `spin 0`, argument given, so the default must not run).
10. **Step limit on finite programs.** Only the guarantees of the contract are
    tested: endless programs reach `--steps 1000000` (status 3). There is no case
    for "fewer than 1,000 calls stays under 1,000,000 steps", because accept
    cases run without `--steps`.
11. **Non-tail endless recursion** (`limit_nontail_recursion_endless`) and endless
    growth (`limit_growing_list`) must reach the step limit before exhausting
    memory; the contract says every limit is reached by a program that never stops.
12. **Constants evaluated once.** Observable only through cost:
    `order_constant_evaluated_once_cost` uses 1000 reads of a constant that takes
    1,000,000 loop rounds; without caching it needs 10^9 rounds.
13. **Float format at `f32` subnormals and thresholds.** `1e-45` at `f32` reads as
    the smallest subnormal (1.4e-45) and prints `1e-45` (shortest digits that read
    back as the same `f32`). Thresholds `e = -5, -4, 15, 16` are tested at `f64`,
    `f32` and `Real` (`float_*_threshold_*`).
14. **`nan`** always prints `nan`, whatever the sign or payload.
15. **Warnings.** `prog_numpat_first_arm_wins` contains an unreachable arm, which
    gives a warning on standard error; the test looks at standard output and status
    only.
16. **Typing of untyped constants used at several types** follows `elab.md` round 3
    (`int_untyped_constant_*`).
17. **Distinct `Meters := distinct f64`, `cast f64 m`** inside arithmetic is written
    with explicit casts on both sides; there are no operators on distinct types.
18. **`show_T` at top level** returns a `str`, so a `main` that is `prim.show_i64 x`
    prints raw (`print_str_show_is_raw`).
19. **Capacity cases** write up to 1.3 MB of output (`cap_print_nested_list_100k`).
    The expected files are generated by the script.
20. **NUL byte.** The `.out` of `print_str_nul_raw` contains the byte 0.

## Cases that depend on a reading and could be wrong

`print_type_value`, `print_proof_value`, `print_distinct_over_union_in_constructor`,
`reject_main_brace_parameter` (rejected either by elab or by the main rule),
`reject_syntax_*` (status 1 assumed), `order_constant_evaluated_once_cost` (cost),
the `limit_*` programs that depend on memory not running out before the limit.

## Triage by the lead (2026-12-04)

First run against the implementation: 684 of 685 passed. The one failure was
a mistake in the case (`int_div_mod_unsigned_u8`: the literal `1000` is out of
range at `u8`); it now uses `200`. The questions above are answered in
`docs/run.md`, "Clarifications added after round 1". Cases named `lead_*`
were added by the lead, with outputs computed by a separate Python model.
