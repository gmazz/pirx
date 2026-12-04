# Notes on the `core` test corpus (round 4, part 1)

Written from `docs/core.md`, `docs/elab.md` (rounds 1 to 4) and `docs/run.md` only.
Every expected value was computed with a Python model of the contract
(`scratch/tester-core/genlib.py` and the `gen_*.py` files). Every case was also run
against a reference of the library written in Pirx and checked with `pirx-stable`
(`scratch/tester-core/prelude.px`, `check.py`), so the programs are valid apart from
the library itself. Cases whose reference check is skipped are marked below.

Layout: `elab/accept`, `elab/reject`, `run/accept` (with `.out`), `run/reject`,
`run/limit`. Names start with `core_`; a reject partner of an accept case has the same
name plus `_wrong`. Not every accept case has a partner: partners exist for every fifth
case and for every case that pins a semantic point (stability, argument order, nesting
of folds, stops at the deciding element, boundaries).

## Questions, ambiguities and gaps, with the reading chosen

1. **Which key is stored when an insert replaces an entry with an equal key.** The table
   says "replacing an entry with the same key", where the same key means that neither is
   less. When the two keys are `=`-different (for example 11 and 21 under an order on
   remainders) the contract does not say whether `to_list` shows the old or the new key.
   Reading: not observed. `core_maps_key_equality_by_order_only` looks at size and
   values only; `core_maps_key_equality_by_order_only_get` checks that `get` finds the
   entry through an equal key.

2. **`maps.remove` of an absent key "is `m` itself".** `core_maps_remove_absent_key_gives_same_map`
   asserts `maps.remove (_ < _) 9 m = m` by `refl`, although the notes say `=` on maps is
   not promised to hold by `refl`. Reading: "m itself" is a promise for this case (a
   rebuilt but identical tree also satisfies it). If the lead disagrees, drop that case.
   Everything else compares `maps.to_list`, `keys`, `values`, `size`.

3. **Strings by `refl`.** The contract says string functions have values at run time only.
   The reject cases use non-trivial inputs only (`concat` of two strings, `join` of two,
   `repeat 2`, `repeat 1`): `core_strings_*_not_by_refl`. `concat Nil`, `repeat 0 s` and
   `join sep Nil` may reduce to `""` in the kernel (no `append_str` is involved), and a
   `join` of one string may reduce to that string, so none of them is tested either way.
   `strings.repeat 1 "ab" = "ab"` is expected to be rejected (`append_str "ab" ""` is stuck);
   an implementation that special-cases `n = 1` would fail that one reject case.
   Accept-side check of the types only: `core_scope_strings_functions_type_check`.

4. **"Stops at the first element that decides".** Observable for `any`, `all`, `find` and
   `member` (a `partial` function applied only after the deciding element:
   `core_lists_*_stops_at_deciding_element` for `refl`, `core_run_lists_*_stops_before_a_looping_element`
   at run time). Not observable for `nth` (and `head`, `take`, `drop`): evaluation is strict,
   so any element is already evaluated when the list is built
   (`core_limit_lists_argument_is_evaluated_before_the_call`). Only a step count could tell.
   Elab versions are weaker than the run versions: a `partial` function is opaque in the
   kernel, so they only show that the result does not depend on the later element.

5. **`sort`.**
   - Only strict orders are tested; the contract does not say what a non-strict `lt` such as
     `<=` does to stability.
   - A sort of the empty or a one-element list is expected to make no call to `lt`
     (`core_run_lists_sort_of_one_element_needs_no_comparison`); a sort of two elements must call it
     (`core_limit_lists_sort_calls_the_order_on_two_elements`). Both follow from the contract only
     indirectly.
   - "On the order of n log n steps" is tested through capacity cases only (100k pseudo-random,
     300k pseudo-random, 300k ascending, 300k descending, 200k with three distinct values,
     100k stable pairs). No step count is tested.

6. **Looping order for maps.** `limit` cases only use maps that already have an entry
   (`insert`, `get`, `remove` must compare with the root at least once). Whether the order is
   called on the empty map is not specified and is not tested.

7. **Cost of boundary arguments.** The contract says what `take`, `drop`, `nth` do beyond the
   length and what `range` does when `hi <= lo`, but not their cost.
   `core_run_lists_take_drop_nth_huge_counts` uses counts of 10^6 and 10^20, and
   `core_run_lists_range_large_values` uses `range (10^20 - 1) (10^20 + 3)`. These assume the cost
   follows the length of the list and of the result, not the numbers. An implementation that
   recurses on the number would never stop on them. The `refl` versions use small counts
   (100) so that a kernel step budget is not the thing being tested.

8. **Kernel budget for `refl`.** "Short lists" is not defined. The largest `refl` inputs are:
   `sort` of 12 elements (`core_lists_sort_twelve_elements*`), twenty map inserts
   (`core_maps_insert_twenty_*`, `core_maps_remove_evens_of_twenty`, `core_maps_remove_half_then_size`),
   30 mixed map operations (`core_maps_mixed_operations_30_*`), `lists.range 0 1000` with `last`
   (`core_lists_range_last_element`) and `length (range 0 100)`. If one of them hits the kernel
   limit ("too large for the kernel", status 1) with a correct library, that case needs another look.

9. **Capacity of the string functions.** `docs/core.md` says no function on lists is quadratic, and the
   string functions are built on `prim.append_str` only. A left-to-right append makes `strings.concat`
   quadratic in bytes. `core_cap_strings_concat_300k_pieces` (300,000 pieces) and
   `core_cap_strings_join_100k_pieces`, `core_cap_strings_repeat_100k` follow the contract literally.
   `core_cap_strings_concat_20k_numbers` is a milder version. If the lead thinks 300k is too
   harsh for strings, drop the first.

10. **Scope forms that `pirx-stable` cannot check** (reference check skipped for these): `lists.Nil` /
    `lists.Cons` (`core_scope_qualified_list_constructors`; the contract says `Map` constructors are
    reachable as `maps.NAME`, round 4 says public constructors work qualified; read as the same for
    `List`), and `use core.lists` in three forms plus `use core.maps (insert, empty, size)`
    (`core_scope_explicit_use_core_*`). The own-definition cases (`core_scope_own_*`) shadow `List`,
    `Nil`, `Cons`, `Map`, `lists`, and a function named `length`; they were checked in isolation.

11. **Extra public names.** The reject cases `core_lists_function_is_not_in_maps` (`maps.length`),
    `core_maps_function_is_not_in_lists` (`lists.insert`) and `core_lists_map_is_not_unqualified`
    (plain `map`) assume the modules export exactly the names of the tables (plus constructors).
    If a module has an extra `pub` helper by one of those names, they fail; `core_*_unknown_name`
    (`NAME.nope`) are safe.

12. **"Pipeline-style".** `|>` is not supported in this round, so "last-argument call" is read as the
    plain data-last positional call, nested (`core_lists_pipeline_*`, `lists.take 3 (lists.sort ...)`)
    and, separately, with named arguments in every function (`*_named_arguments`). The parameter
    names used are those of the tables: `xs`, `ys`, `f`, `init`, `p`, `n`, `i`, `lo`, `hi`, `x`,
    `eq`, `lt`, `key`, `value`, `m`, `d`, `o`, `r`, `sep`, `s`. The table does not name the parameter
    of `lists.concat` (`xss`), so no case names it.

13. **Function values.** Cases pass `lists.length`, `lists.head`, `lists.tail`, `lists.is_empty`,
    `prim.add_nat`, `prim.lt_nat`, `prim.eq_nat`, `prim.show_nat` and `maps.empty`-typed constants
    as values (`core_lists_map_length_as_function`, `core_lists_fold_prim_function_value`,
    `core_scope_functions_as_values_have_contract_types`). They rely on the rule that a function name
    alone is the function with its implicit parameters inferred, and on the explicit parameter
    lists of the tables being the function types. `core_scope_functions_as_values_have_contract_types`
    pins the table types literally (for example `lists.take : (nat, List nat) -> List nat`).

14. **Output of constructors with function fields.** `core_run_lists_function_elements_print_as_fn`
    expects `Cons <fn> (Cons <fn> Nil)` (a function prints as `<fn>`, no parentheses). The print
    format is from `docs/run.md`, not from `core`.

15. **Holes in theorem statements.** Many cases write `(_ < _)`, `(_ + 1)` inside theorem
    statements, as the round 4 text allows. The reference check desugars them by hand because
    `pirx-stable` rejects them there.

16. **Wrong-reason rejects.** Reject cases were checked to fail with `pirx-stable` for the intended
    class of error (unknown name, type mismatch, missing/extra argument, not equal by computation),
    but the messages of the real compiler may differ; the tests look at the status only.
    `core_lists_take_negative_count`, `core_lists_range_negative_bound` and `core_lists_drop_float_count`
    depend on the literal rules of round 1, not on `core`.

17. **Cases I am less sure about** (expected result follows the contract but through a reading):
    `core_maps_remove_absent_key_gives_same_map` (2), `core_run_lists_sort_of_one_element_needs_no_comparison` (5),
    `core_run_lists_take_drop_nth_huge_counts` and `core_run_lists_range_large_values` (7),
    `core_cap_strings_concat_300k_pieces` (9), `core_scope_qualified_list_constructors` (10),
    `core_strings_repeat_one_not_by_refl` (3), `core_lists_function_is_not_in_maps`,
    `core_maps_function_is_not_in_lists`, `core_lists_map_is_not_unqualified` (11).

## Triage by the lead (2026-12-04)

First run against the library: 854 of 855 passed. The one failure
(`core_maps_remove_evens_of_twenty`, by `refl`) exceeds the kernel's depth
budget; it was reduced to sixteen keys. The questions above are answered in
`docs/core.md`, "Clarifications added after the first round".
