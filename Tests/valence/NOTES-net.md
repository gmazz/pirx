# Tester notes: net round (docs/net.md)

Independent corpus written from the contract text only (`scratch/lead-net/` was never read).

## Layout

| Path | What |
| --- | --- |
| `model.py` | my model of the contract in Python: `net` (show, same, check, canon), `reduce` (run), `lower` (translate, entries, data), a reader for net text and a mini reader for kernel text and declarations |
| `genlib.py`, `envs.py` | emitters (net/term to Pirx source), case registry, shared environments |
| `gen_net.py`, `gen_reduce.py`, `gen_lower.py` | the case generators; `gen_all.py` runs them and writes `cases/` and `cases_ambiguous/` |
| `cases/NAME.px`, `NAME.out` | the corpus (copy `*.px` and `*.out` to `Tests/valence/accept/`; do NOT copy the `lib` symlink, `accept/lib` already exists) |
| `cases_ambiguous/` | 5 cases that depend on a reading of the contract I am not sure of (see below); not part of the main corpus |
| `ref/lib/net.px` | a real reference implementation of `lib.net` in Pirx (written by me from the contract) |
| `ref/lib/reduce.px`, `lower.px` | STUBS: the right types and signatures; `total` and `show_stats` are real, `run`, `translate`, `entries`, `data` are fake |
| `check_logs.py` | runs the model on the benchmark terms and on the nets of `netsups.px` and compares with `Tests/valence/logs/nets.log` and `sups.log` |
| `check_envs.py` | every environment used by the `lower_` cases is accepted by `pirx kernel` |
| `run_ref.sh [PREFIX] [DIR]`, `check_stub.sh` | run cases through `pirx run` against `cases/lib -> ../ref/lib` (cases/lib is a symlink to the reference modules) |

Regenerate: `cd scratch/tester-net && python3 gen_all.py` (needs `.lake/build/bin/pirx` for the kernel normal forms of the `lower_e2e_` cases; it runs `pirx kernel` on a temporary `.pk`).

To run the corpus against the real modules: copy the cases to `Tests/valence/accept/` (where `lib` is a symlink to `valence/lib`) and run `Tests/run_interp.sh Tests/valence`, or point a `lib` symlink next to `cases/` at `valence/lib` and use `./run_ref.sh`.

## Counts

Main corpus 382: net 76, reduce 163, lower 143 (of which 31 are `lower_e2e_`). Ambiguous 5. This is above the 200-300 asked for; the cheapest cuts are the `reduce_seed_*` (13) and `lower_bench_*`/`lower_e2e_*` cases if the corpus is too slow (they are the only ones with 100+ interactions).

## What checked the expected outputs

* `net_` cases (76): model AND the real Pirx reference `ref/lib/net.px`; all 76 print exactly the `.out` (the two modules are independent code in different languages, written by me from the same text).
* `reduce_` and `lower_` cases: model only. The model reproduces EVERY line of `nets.log` (46 terms, both modes: verdict class, interaction count, entry count, every counter) and of `sups.log` (27 nets: result net and every counter): `python3 check_logs.py` prints `terms 46 mismatches 0`, `sups 27 mismatches 0`. That validates the reducer rules, the label rule, the translation (dups, captured variables, lifted entries, recursor entries; in both modes) as far as counters and entry counts show. It does NOT validate: the printed order of the book, the names `R:k` of lifted functions in a case with nested functions, variable and label numbers after `canon` in the printed nets (the logs never print a translated net).
* Against the stubs the `lower_` and `reduce_` programs only elaborate and run (`check_stub.sh`: no `PARSE ERROR`/`LOAD ERROR`, exit 0). For `lower_e2e_` the `kernel ...` lines were additionally compared with the real `kernel.normalize`/`kernel.show` output (they agree). `reduce_stats_*` and `reduce_total_sum` ran against the real `total`/`show_stats` of the stub, and pass.

## Contract ambiguities, silences, contradictions (most important first)

1. **Reading a variable consumes it (contradicts the text of "Head reduction", fixed by the log).** The text says only "A variable that received nothing: stop, `NotData "unbound variable"`". With that reading `church_inline` in `Direct` mode (log: `not data (unbound variable), 20 interactions, app_lam 9 app_sup 2 dup_lam 5 dup_sup 3 dup_swap 1`) does not stop: my first model went on for 199,989 APP_LAM until the budget. The log is reproduced exactly when a place is emptied as soon as it is read (a second read of the same variable then finds nothing). I followed the log. Cases that depend on it: `reduce_notdata_unbound_variable`, `lower_e2e_church_inline`, `lower_e2e_ack_2_3` (Direct side), `lower_bench_*` do not run it. `reduce_budget_omega` stops before the error (budgets 0, 4, 10) on purpose.
2. **Book order of lifted functions.** "An entry is added to the book when its name is first met in the walk" is said for constants; for functions the text says only that the name is taken when the function is met, before its body is walked. I put the function's entry at that point (pre-order): a function's entry comes before the entries of the constants first met inside its body. A post-order reading gives a different book order. Affects the printed book of every `lower_` case with a lifted function whose body meets a new constant or another function (e.g. `lower_fn_nested_capture` prints `@:0` before `@:1`; `lower_entries_bench_*`, `lower_bench_*`). Run results never depend on the order.
3. **`Let`: when does the new function take its number?** "`(F v')` where F is the function `fn x b`; `v` is walked before `b`". I take: walk `v` first (functions inside `v` are numbered first), then meet `F` (its number), then walk `b`. The other reading (F numbered before `v`) swaps numbers when `v` itself contains a function. Only `cases_ambiguous/lower_let_in_value` depends on it; all other let cases have no function in `v`.
4. **Partial constructor application: given arguments are walked inside the new function.** The function `fn y1..yr (con T ...)` gets its number first, then the given arguments (which are its fields) are walked as part of its body, so a function inside a given argument has a larger number and captured variables of the arguments become entry parameters. Only `cases_ambiguous/lower_ctor_partial_fn_arg` depends on a function number here; `lower_ctor_partial_captures` depends on the capture reading (arguments inside the body).
5. **Labels of `Sup` in an entry.** "every label `l` of the entry becomes `F + l`, and F grows by one more than the entry's largest label": I count both `Sup` and `Dup` labels, both for `main` (F's start: this is confirmed by `sups.log`, `double_sup` and `add_two_labels`) and for entries (no log evidence: the entries of the logs come from `lower` and have only dups). Depends: `reduce_label_entry_sup_shown`, `reduce_label_f_grows_by_largest`, `reduce_label_entry_two_labels`, `reduce_label_main_dup_vs_entry_sup`, `reduce_label_sup_in_entry_with_main_sup`, `reduce_normal_*`, `reduce_label_no_labels_in_main`.
6. **`check` of a `Con`/`Mat` whose second part is not a chain** (e.g. `Con 1 Era`): condition 1 talks about `End`/`More` only; I leave it out of the corpus (`cases_ambiguous/net_check_con_non_chain`, my reference refuses it). Likewise `items (More a Era)` (`cases_ambiguous/net_items_unfinished_chain`, my reading: `[a]`) and `show` of such nets (never tested).
7. **Shadowed duplicate entry that is ill-formed** (`cases_ambiguous/reduce_book_name_twice_second_illformed`): "for the first entry of the book (in order) that fails `check`" read literally checks every entry, shadowed ones too; I took that. The other reading (only entries that can be reached, first of each name) gives `Data`.
8. **A recursor application's erased positions** are read as 0-based argument positions `0..P` (parameters and motive) and `P+1+C .. P+C+I` (indices); the text says "positions below `P + 1`", matching. Unapplied or under-applied recursors just have fewer arguments (`lower_rec_unapplied`).
9. **`translate` of a constructor with unsupported fields**: the contract places the `Err` on recursor entries only; I never ask for the `Err` from a constructor of `Inf`/`Loop` (only `lower_entries_loop_rec`, `lower_entries_inf_rec` ask via the recursor).
10. **Entries that are in `Direct` mode for recursor types in Prop** use the same special cases as `Lifted` (no `Bj` entries exist anyway).
11. **`data` of a `NatLit` when `Nat` is not standard**: the text gives `net.number n` without a condition; `lower_data_literal_no_nat` tests that (translate does refuse it).
12. **`show` of a `Con` with `End` as its fields** prints `(con T)`; the text says so for "no fields". `Con T x` with a non-chain `x` is never shown.
13. **Names of lifted functions in the main term** are `:0`, `:1`, ... (empty root, then `:` and the counter), per "R:k".
14. The contract says `pub mat`; the lead's correction renames it `cases` (used in all cases and in my reference).

## Disagreements with the logs

None in results: the model reproduces `nets.log` and `sups.log` line for line (with reading 1 above, which the text alone does not give).

## Compiler

Nothing odd found. All 382 programs elaborate and run (against the stubs and the reference), `embed` works through the `lib` symlink, qualified record types and constructors in patterns (`reduce.Data v s`) work. (One mistake of mine, an unterminated `cat >` waiting on stdin in a shell command, hung once; not a compiler matter.)

## Not covered / not verified

* `reduce` and `lower` were not implemented in Pirx by me: their `.out` files rest on the Python model alone (strongly checked by the two logs, see above), so a wrong guess of mine on the points listed under "does NOT validate" would show up as a failing case that is in fact the implementation being right. The ambiguity list names them.
* Deep nets and performance of the real modules: no case is above about 400 interactions except the `reduce_seed_*` and `lower_e2e_` cases (largest a few hundred to a few thousand). `run`'s promise "ends on any input with a finite budget" is tested only by `reduce_budget_infinite*` and `reduce_budget_omega`.
* The real `kernel.parse` is used for every term given as text; terms with free variables, unknown constants and string literals are built with `kernel.Var/Const/StrLit` directly.
* `lower` on terms the kernel would refuse (ill-typed) is covered only by a few (`lower_pi_not_walked`, `lower_unknown_in_erased`, `lower_data_field_not_data`).
* Quot constants: one case (`lower_quot_constants`).
* `Direct`-mode `entries` for several types is only in `lower_entries_*` (each prints both modes).

## Lead's triage (2026-12-05)

The 382 cases and the 5 doubtful ones were run against the implementation
when it arrived: 386 passed at once. The one failure was in the test itself
(`reduce_outcome_fields` had one closing parenthesis too few; fixed here and
in `gen_reduce.py`, expected output unchanged). All 387 are in
`Tests/valence/accept`.

The doubts are settled in `docs/net.md`, "Clarifications added during the
round", every one in the way the tester read it: reading empties a place (1);
a lifted function enters the book when its name is taken (2); in a `Let` the
value is walked first (3); a constructor with too few arguments takes its
name first (4); `Sup` labels count for `F` (5); the second part of a `Con` or
`Mat` must be a chain (6); every entry of the book is checked, hidden ones
too (7); positions count from 0 (8); unsupported recursion is an `Err` at the
recursor's entry only (9); `data` of a literal needs no `Nat` (11).

The cases `lead_net_*` are the lead's: 65 programs generated from an
independent Python model (`scratch/lead-net/gen_probes.py`): 30 files of
random typed terms through both translations against the kernel (240 terms),
30 files of random hand-built nets with budgets (300 nets, every rule and
every `NotData` reason), 5 files that print translations (20 terms). Three
more batches with other seeds (195 programs) were run and not kept; all
passed.
