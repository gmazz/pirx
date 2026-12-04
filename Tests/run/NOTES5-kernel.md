# Notes on `Tests/kernel-r5` (tests for `core.kernel` and `embed`)

Written from `docs/core-kernel.md`, `docs/elab.md` (round 5), `docs/kernel-format.md`
and the other docs, without looking at the implementation. Expected outputs of cases
that print `show` of data come from a stand-in module written in Pirx; every claim about the
kernel (accepted, refused, normal forms) was checked with `pirx-stable kernel` on the
equivalent text. Cases whose expected result rests on a reading below are marked
"reading" in the list.

## How the cases are built

- `run/accept`, `run/reject`, `run/limit`, `elab/accept`, `elab/reject`, each with the
  data and helper modules it needs in subdirectories whose names start with `ker`
  (`kerdata/`, `kerlib/`). Each directory has its own copy of the shared data files.
- Environments come from `kerdata/nat.pk` (the shelf of the worked example), `kerdata/rich.pk`
  (all eight kinds of constant except quotients, universe polymorphic constants, a `String`
  axiom), `kerdata/quot.pk` and `kerdata/quot2.pk` (quotients), `kerdata/seed.pk` (a copy of
  `Tests/shelf/src/seed.pk`: `cong`, `sym`, `trans`, lists).
- Outputs avoid `Err` messages and avoid the raw result of `infer` and `whnf`: they print
  `Ok`/`Err` as booleans, `show (normalize ...)`, names, counts, or compare with `is_def_eq`.
- Language traps hit while writing (all in the stable compiler, listed because the
  implementer's own Pirx code may meet them): a parameter named `type` is a keyword; a function
  named `names` with a typed parameter, `names (e: Env) : ...`, is read as the grouped-parameter
  node `(names a b)` and fails with "unknown name"; `row` and `loop` cannot be used as function
  names; `==` does not work on unions, options or lists; `where` takes its binding on the same
  line (`where k := ...`). The built-in `kernel.names` is not affected, and some cases call it
  unqualified (`names e`) after `use core.kernel`, so that path is exercised.

## Questions, ambiguities and gaps, with the reading chosen

1. **`show` of a `Let`, and of an application whose head is a lambda.** The table says "as the
   `nf` command prints", but `nf` never prints a `let` or a redex. Reading: the text format of
   the contract, binder named by depth, the body one binder deeper: `(let (x0 A a) x0)` and
   `((fn (x0 A) x0) a)`. Cases: `ker_show_let`, `ker_show_beta_redex`,
   `ker_show_app_head_variants`.
2. **`show` of levels that are not numerals or single parameters.** "After simplification"
   is not specified for a printer that is given a term, not run through `nf`. Reading: only
   `(max u v)` and `(imax u v)` on two distinct parameters, `(succ u)`, numerals and parameters
   are shown, in the given order. Cases with `LMax`/`LIMax` of closed levels go through
   `normalize` (`ker_universe_level_expressions_in_sorts`, `ker_normalize_*`), not through `show`.
3. **`normalize` of `Nat.zero`.** `nf` prints the constant `Nat.zero` as `Nat.zero` but a
   reduced `0` as `0`, `Nat.succ Nat.zero` as `1`. No case depends on the first form
   (the cases avoid normalizing the constant `Nat.zero` alone and print results of
   arithmetic on literals), but the ambiguity is worth a line in the contract.
4. **`type_of` and `value_of` return what was stored.** Cases compare the shown type of
   constants like `id`, `const2`, `Eq`, `Eq.refl`, `List`, `List.cons` with the text printed by
   `(type ...)` of the stable kernel; this assumes the stored type is the declared one (the
   kernel's own `pi` of the parameters) and not a normalized copy. Cases
   `ker_type_of_monomorphic`, `ker_type_of_with_level_params`, `ker_type_of_new_definitions`,
   `ker_value_of_*`, `ker_universe_names_chosen_by_the_text`. Reading: the declared form.
   `ker_type_of_shape_matches_constructors` assumes `(pi (T (sort u)) (-> T T))` is stored as
   `Pi (Sort (LParam "u")) (Pi (Var 0) (Var 1))`.
5. **Names of level parameters of recursors** are not specified; cases only count them
   (`ker_level_params_of_recursors`: `Nat.rec` 1, `Eq.rec` 2, `List.rec` 2, `False.rec` 1).
   Also the order of the extra parameter (first, per kernel-format.md) is not tested by name.
6. **`kind` of the quotient constants.** `Kind` has one `Quot`. Reading: the four constants
   `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` all have it; only `kind "Quot"` is tested
   (`ker_kind_each_kind`, `ker_quot_names_and_kinds`). The order of names after `(quot)` is
   read from the order of the table in kernel-format.md: `Quot Quot.mk Quot.lift Quot.ind`
   (`ker_names_quot_constants`, `ker_quot_names_and_kinds`).
7. **`limit`.** (a) The unit "step" is not defined; the cases use margins of two orders of
   magnitude: a limit of 20 against a computation of 5000 unary steps (must be `Err`), and a
   limit of 100000 or more against tiny ones (must be fine). (b) Per call or cumulative:
   the table says "each later call ... once it has used about `steps` steps", read as per
   call; no case depends on the difference. (c) `limit 0`, and `limit` applied twice, are
   not tested. (d) `limit` is tested through `normalize`, `is_def_eq`, `check` and `infer`,
   not `whnf` (whnf of a unary sum is cheap, the head is fixed after one step).
   Cases `ker_limit_*`.
8. **Standard budget.** The doc says the standard budget applies; the cases assume that
   `add 100000 100000` on unary naturals is an `Err` (kernel-format.md: "unary recursion
   deeper than about 20,000 steps") and `add 5000 5000` is fine
   (`ker_limit_standard_budget_errs_on_huge_unary_work`, `ker_load_budget_in_text`).
9. **Contexts that are themselves bad.** The rules list bad terms, not a bad `ctx`. Reading:
   a `ctx` entry that has a `Var` past the entries after it, an unknown constant or an `LParam`
   is an `Err` (`ker_malformed_context`). An entry that is well formed but not a type
   (`NatLit 3`) is not tested.
10. **`parse` does not necessarily type-check.** Only well typed terms are given to `parse`
    in the cases. Not tested: a literal when `Nat` is not declared (`parse "5" empty`), `parse`
    of an ill-typed application, negative numbers. The error cases are syntax errors, unknown
    names, reserved words, a bare name that needs levels, a wrong number of level arguments,
    and a level that is not a parameter (all listed in the format).
11. **Level numerals in `parse`.** `Type` is read as `Sort (LSucc LZero)`, `(Type 1)` as
    `Sort (LSucc (LSucc LZero))`, `(sort 2)` as `Sort (LSucc (LSucc LZero))`, `(@ id 1)` as
    `Const "id" [LSucc LZero]`, compared with `same` (`ker_parse_*`). Levels with `max`/`imax`
    are compared with `is_def_eq` only.
12. **`show` then `parse`.** `ker_show_then_parse_gives_same_term` and
    `ker_parse_then_show_roundtrips_normal_forms` assume the printer and reader are inverse on
    closed terms with numeral levels, binder names `xN` included (a binder named `x0` hides
    nothing because it is a binder).
13. **Different types in `is_def_eq`.** Taken from kernel-format.md ("terms of different types
    are not equal"): the answer is `Ok false`, not an `Err` (`ker_is_def_eq_closed_false`,
    `ker_infer_three_variables_dependent`: `Var 1 = a` against `Var 1` as a type).
14. **`add_def` of a reserved word or empty name.** "malformed name" is read as: empty, with
    a space or a parenthesis, starting with a digit, or a reserved word of the text format
    (`fn`, `pi`, `Type`, ...). Cases `ker_add_def_malformed_names`, `ker_add_axiom_names`,
    `ker_load_reserved_and_bad_names`. Names with `.`, `_`, `'` and digits inside are fine.
15. **Error message and position text.** The contract says `"LINE:COL: MESSAGE"` but there is no
    string function in `core` that can look at a prefix, so no case looks at it.
16. **`embed`**:
    - a path with `./` segments, a trailing `/`, or symbolic links is not specified: not tested;
      the empty path and a directory are tested as errors (`ker_embed_empty_path`,
      `ker_embed_directory`), reading: "not a readable file".
    - `..` anywhere in the path is an error even if the file is inside the directory
      (`ker_embed_dotdot_inside`), as the text says "may not ... contain `..`".
    - the path is relative to the directory of the module's own file, not to the root:
      `ker_embed_module_path_is_module_relative` (a module in `kerlib/` that embeds
      `kerdata/a.txt`, which exists next to the root) must fail, and
      `ker_embed_same_name_two_dirs` needs two different files with one name.
    - `embed "x" = "literal text of x" := refl` is accepted (`ker_elab_embed_is_a_string_literal`):
      reading of "an ordinary string". If the compiler keeps the text opaque this case is
      wrong, not the implementation.
    - a parameter named `embed` (not a module-level definition) is not tested.
    - the root module's own file directory is the directory of the file given on the command
      line, so data sit in `kerdata/` next to the case.
17. **Deep terms.** The kernel limits nesting to 10,000. Terms 100,000 deep (built by Pirx
    recursion) must give a result of either kind, not a crash (`ker_malformed_never_crashes_deep_terms`):
    only "no crash" is checked. The same call includes `parse (show t)` on the deep term.
18. **Hash.** Only equality of hashes of `same` terms and the bound `< 2^64` are promised.
    `ker_hash_buckets_terms_without_losing_any` additionally assumes that three small, different
    terms (`Var 0`, `Var 1`, `NatLit 5`) have three different hashes; drop it if that is too strong.
19. **Cost.** `ker_cost_*` follow the contract sentence on 100,000 calls of `check`; the others
    (30,000 `is_def_eq` plus `normalize`, 20,000 `load`, a term of 131069 nodes) are my own
    extension of "proportional to its size".
20. **`kernel` names in elab.** `use core.kernel (nope)` is an error (listed name not public);
    own `kernel` hides the row; an imported module bound to `kernel` hides it too. `use core.kernel`
    twice (plain and aliased) is accepted. `Env` has no fields, no operators, no patterns.
21. **`partial` and `Env`.** `partial f (n: nat) : Env := empty` is accepted
    (`ker_elab_partial_returns_env`); other kernel types (`Term`, `Level`, `Kind`) are unions with a
    constructor without a recursive field, so they have a value by the existing rule.
22. **Does `pirx run` print an `Env` inside a constructor without parentheses?** Read from run.md:
    only constructors with a field and numbers starting with `-` get parentheses, so `Some <env>`
    and `Ok <env>`.

## What is not covered

- Messages of any `Err`.
- `limit 0`, `limit` twice, `limit` per call versus cumulative.
- `parse` of ill-typed terms; `parse` of literals with no `Nat`.
- Non-UTF-8 bytes inside `load` text (no way to build one from a `str`).
- Quotients beyond the computation rule of `Quot.lift` and names/kinds (`Quot.ind` has no rule).
- The `embed` file being changed after elaboration (it is read once).

## Triage by the lead (2026-12-04)

First run against the implementation: 415 of 417 passed. The two failures
were mistakes in the expected output (`ker_show_length_and_concat`: the text
has 10 characters, not 9; `ker_embed_env_from_module`: one closing
parenthesis too many); both are corrected. The questions above are answered
in `docs/core-kernel.md`, "Clarifications added after the first round".
Cases named `lead_*` were added by the lead.
