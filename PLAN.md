# Pirx compiler: implementation plan

Spec: `Pirx_Language_Specification_Draft_0.2.md`. Implementation language: Lean 4
(toolchain pinned in `lean-toolchain`). Milestones follow section 21 of the spec.
Each step lists what "done" means. Status: `[ ]` open, `[~]` in progress, `[x]` done.

## Ground rules

- Only build what the spec has settled. Open questions (section 21) are not
  implemented; where the reader needs a choice the spec does not make, the choice
  is recorded in "Decisions" below and flagged for the spec.
- Every module has tests before the next module builds on it.
- The interpreter (M1) is the reference behavior; backends are tested against it.
- No Mathlib. Core Lean and `Std` only, to keep builds fast.

## M0. Reader (steps 1-6 done)

Contract: `docs/reader.md`. Entry point: `Pirx.read : String -> Except ReadError (Array Tree)`.

1. [x] Project scaffold: lake package, `Tree` type and printer, `pirx read FILE`, test runner.
2. [x] Lexer: tokens, numbers, strings, chars, comments, `spaceBefore` flag,
   layout (indent/dedent, line continuation on a leading binary operator, free
   newlines inside brackets). Owner: reader agent.
3. [x] Parser, tier 1: operator table, application, named arguments, holes,
   index and slices, array literals, braces, tuples, `fn`, `if`, `let`, `where`,
   `match`, `do`, definitions (typed params, defaults, result types, `where`
   requirements, element heads), type expressions, `var`, `use`, quote/unquote.
   Owner: reader agent.
4. [x] Parser, tier 2: `type`/`record`/`distinct`, `trait`/`impl`, `extern`,
   `macro`, `with`, `when`, `defer`, `by`, `loop`, annotations, `deriving`.
   Tree shapes are chosen by the implementer and added to `docs/reader.md`.
   Owner: reader agent.
5. [x] Test corpus written from the spec, independently of the implementation:
   golden trees for tier 1, accept-only for tier 2 and every example in section
   20, reject cases. Owner: testing agent.
6. [x] Triage: run the corpus against the reader; each mismatch is a reader bug,
   a test bug or a spec gap. Owner: lead.
7. [ ] Quote and unquote evaluation over trees (needs the M1 interpreter for `~x`
   values; the reader only produces `quote`/`unquote` nodes).

Done when: every section 20 example reads, all golden tests pass, `pirx read`
prints one tree per top-level form.

## M1. Type checker and interpreter

1. [x] Shape solver: linear arithmetic over sizes (spec section 4, rules 3 and 4),
   standalone, with its own tests. Owner: solver agent.
2. [x] Kernel terms (rules in `docs/kernel.md`, decisions 1 to 6 approved 2026-12-02; text format in `docs/kernel-format.md`): the 7 forms plus literals, de Bruijn or locally nameless,
   substitution, universe levels. Blocked on the "kernel rules" open question for
   anything beyond the term data type.
3. [x] Kernel checker (`docs/kernel.md`, `docs/kernel-format.md`, `pirx kernel`):
   round 1 levels, terms, declarations, inference, equality; round 2 inductive
   types, recursors, record eta, Nat literals and arithmetic, quotients.
   367 cases in Tests/kernel. Not done: mutual and nested inductives, string
   literal unfolding (both wait for `core`).
4. [x] Name resolution and scopes (contract `docs/resolve.md`, `pirx resolve`): modules, `use`, `var`, `pub`, block scopes
   (`with` opens one, `when` does not).
5. [x] Desugar pass (contract `docs/desugar.md`): holes become functions,
   definitions get one normal form, grouped parameters split, `var` types
   filled in. Remaining part of this step, done with step 4 because it needs
   scopes: auto-bound sizes and type variables (with the typo warning).
   Original wording: hole resolution and light signatures: `_` boundaries, grouped parameters,
   `var` types, auto-bound sizes and type variables (with the typo warning).
6. [~] Elaborator core (contract `docs/elab.md`, `pirx elab`). Round 1 done:
   definitions, calls with named, default and implicit arguments, `fn`, `if`,
   `match`, `let`, `where`, blocks, tuples, records, unions, distinct types,
   untyped literals and constants, numeric defaults, `refl`. Round 2 done:
   structural recursion one step deep, `partial` definitions (opaque, with a
   result type that has a value), number patterns and `p + N` on `nat`.
   Round 3 done: the operators `+ - * / % == != < <= > >=` and unary `-` on
   the built-in number types, `bool` and `str`, resolved to `prim` functions
   until traits exist; untyped constants built by arithmetic.
   Round 4 done: imports between modules (loaded once, from the root file's
   directory; `pub` names only), `core` reached through implicit `use` rows,
   holes in a type position. 2486 cases in Tests/elab. Not done: `^`,
   recursion more than one step deep or on a measure, definitions that call
   each other, proofs by induction (a branch does not learn its case),
   string patterns, rebinding.
7. [ ] Traits: declaration, `impl`, resolution with the coherence rules,
   pointwise lifting over arrays and functions.
8. [ ] Arrays: index sets (`Fin`, `Range`, enums, products), `tabulate`, index,
   `fold`, `loop`, element definitions, shifted indices, slices, array literals.
9. [ ] Frame rule: lifting over leading axes, prefix agreement, the
   reduction warning.
10. [ ] Bounded arrays and selections: `filter`, `|@`, `group`, `where_at`,
    `capped`, per-selection lengths.
11. [ ] `|>` rule (apply, compose, rejected case) and function arithmetic.
12. [ ] Effects and context: `IO`, `Rand`, `Ctx`, `do`, `with`, `?`, `Result`.
13. [~] Interpreter (contract `docs/run.md`, `pirx run`, runner
    `Tests/run_interp.sh`). Round 1 done: `pirx run FILE` evaluates `main`
    on the checked kernel terms (types and proofs erased, native numbers and
    strings, an explicit stack) and prints its value, across modules.
    1390 cases in Tests/run.
    Not done: effects (`IO`, `do`), the REPL, faster fixed-width integers.
14. [~] `core` in Pirx (contract `docs/core.md`, sources `Pirx/Core/*.px`,
    embedded in the compiler). Part 1 done: `lists`, `maps` (a balanced
    ordered map), `options`, `results`, `strings`, all total. Not done:
    everything that needs traits or arrays; the section 20 examples.

Done when: section 20 examples (except `forces`) type-check and run in the
interpreter; shape errors are reported with source positions.

## M2. Device backend

1. [ ] Array IR after elaboration: first-order, shapes resolved, fused.
2. [ ] Splitter: device eligibility and the size threshold.
3. [ ] StableHLO emission for `tabulate`, index, `fold`, `loop`.
4. [ ] Selections lowered to `select` and segment reductions.
5. [ ] Lowering rules tagged `proved` or `rounded`; `#lower`.
6. [ ] IREE runtime binding: CPU first, then Metal and Vulkan.
7. [ ] Differential tests against the interpreter.

## M3. Host backend

1. [ ] Host IR with explicit reference counting and reuse analysis.
2. [ ] C emission, one file per module, `#line` directives.
3. [ ] Runtime library in C: arrays, strings, reference counting.
4. [ ] Driver: `pirx run`, `pirx build`, cache, C compiler discovery.

## M4. Macros and packages

1. [ ] Hygienic expander with scope sets; `macro`, `intro`.
2. [ ] `tree.of`, compile-time interpreter sandbox, `embed`.
3. [ ] `use pkg.syntax` scoping.
4. [ ] Manifest, lockfile, minimal version selection, git sources.

## M5. Numerics

1. [ ] Reverse and forward mode AD on the array IR, with the masked-gradient rule.
2. [ ] `grad_rule`, zero-cotangent test mode.
3. [ ] Threefry in Pirx, `Rand` threading.
4. [ ] PJRT binding for NVIDIA GPUs and TPUs; DLPack.

## M6. Foreign code and tooling

1. [ ] `extern` with clauses and trust levels; `pirx trust`; `require`.
2. [ ] `vendor` bindings (BLAS/LAPACK first).
3. [ ] Formatter (`pirx fmt`), language server (`pirx lsp`).

## M7. Proofs

1. [ ] Tactic framework, `by`, `simp`, `induction`.
2. [ ] Library of proved array laws.

## V. Proof search system ("Valence", working name; rename pending)

Goal: an AI system that finds theorems and proves code, built on interaction
combinators and type theory, with Pirx as its only language. It replaces the
Valence v0.1 prototype (spec: https://claude.ai/artifact/XS2XFYuYiYM5yyqGQAKx6X).

Decisions (2026-12-04):

- The system is written in Pirx. Lean is used to write the Pirx compiler and
  to check everything: the Pirx kernel is the gate, and an export to Lean 4 is
  the independent referee.
- The kernel stays as built (unrestricted variables, Lean-style rules). Affine
  variables, `dup`, labels and superposition live in a separate net IR made
  from checked terms after erasure. The net is never trusted: what it finds
  goes back through the kernel.
- The shelf is content-addressed: an entry is identified by a hash of its
  type, term and dependencies, and records origin, cost, use count, the axioms
  it depends on and its Lean status.

Steps:

1. [x] Benchmark (`Tests/shelf`, run with `Tests/run_pass.sh shelf`): seed
   definitions (`add`, `mul`, `pred`, `cong`, `sym`, `trans`, lists), 23 goals
   in three tiers (addition, multiplication and cancellation, lists), hand
   written reference proofs for 18 of them, and 12 deliberately wrong terms
   the gate must reject. Sources in `Tests/shelf/src`, rebuilt by
   `Tests/shelf/build.sh`.
2. [x] Lean export of kernel declarations (`pirx export-lean`, contract
   `docs/export-lean.md`, runner `Tests/run_export.sh`): a script that hands
   each declaration to Lean's kernel. Lean accepts both reference files of
   the shelf and refuses all 12 wrong terms; 392 cases in Tests/export; the
   kernel corpus shows no unexplained disagreement between the two kernels.
   Not done: string literals, number literals without the standard `Nat`,
   export of an elaborated Pirx module.
3. [ ] What the compiler needs before the system can be written in Pirx:
   a. [x] elaborator round 2: structural recursion, `partial`, number
      patterns (M1 step 6);
   b. [x] a minimal interpreter (M1 step 13): `pirx run`, native
      arithmetic, strings, printing through the value of `main`; with it,
      operators on the built-in number types (M1 step 6, round 3);
   c. [x] a minimal `core`: lists, `Option`, `Result`, a map (M1 step 14,
      part 1), with imports between modules (M1 step 6, round 4);
   d. [x] kernel terms as Pirx data, and the gate as built-in functions
      (`core.kernel`, contract `docs/core-kernel.md`): `Term`, `Level`,
      `Env`; `load`, `check`, `add_def`, `infer`, `whnf`, `normalize`,
      `is_def_eq`, `show`, `parse` and more; `embed` brings a file in as
      text. The whole shelf benchmark runs through it from a Pirx program.
   Traits (M1 step 7) are not needed for this and move after it.
4. [x] The system in Pirx, stage 1, on trees (contract and results:
   `docs/search.md`; code in `valence/`; tests `Tests/run_valence.sh`): a
   shelf with bookkeeping, five moves (`intro`, `refl`, `apply`, `rewrite`,
   `induction`), iterative deepening on the number of moves with a node
   budget, the kernel as the gate, run logs, and `valence/verify.sh` to the
   Pirx kernel and Lean. `zero_add` is found unaided, then `succ_add`, then
   `add_comm` with both (32 nodes) and without them (483 nodes). In one
   curriculum 20 of the 23 goals are found, four of the five open ones among
   them; `succ_inj` and the two cancellation laws are not (they need a step
   the moves do not have). Every proof passes the kernel and Lean. The logs
   equal those of an independent model, node for node.
5. [x] Net IR (contract and results: `docs/net.md`; code in
   `valence/lib/net.px`, `reduce.px`, `lower.px`; drivers `valence/nets.px`,
   `sups.px`): the interaction calculus with constructors, matches and
   references, a reducer whose every step is counted, and the translation
   of kernel terms by erasure and `dup` insertion. Every function is lifted
   to a reference with an arity; in that form the net agrees with the
   kernel on all 44 benchmark terms with a data result and on 5,260 random
   terms. The plain translation (kept as `Direct`) fails on about 3% of
   them, always with an error. Superpositions run: one sort of a list with a
   superposed element costs 1,521 interactions against 1,781 for the two
   lists apart. Not done: native numbers (they are unary), reading back
   functions, a faster store.
6. [ ] Superposed search: candidates fused in one term, a fast filter on the
   net, the kernel gate on the survivors. Compared with step 4 on the same
   goals.
7. [ ] Harder goals. Stage 1 already finds tiers 2 and 3 except `succ_inj`,
   `add_right_cancel` and `add_left_cancel`; those three, a larger benchmark
   on which the shelf's cost shows (every entry adds moves to every goal),
   then properties of Pirx programs once arrays exist.
8. [ ] Library learning (repeated sub-proofs become shelf entries) and a
   learned guide for the search.

Signals that it works (from the prototype's spec): later proofs use earlier
shelf entries; nodes explored grow slowly from goal to goal; `add_comm` takes
far fewer nodes with the shelf than without.

## Decisions

Reader rules approved on 2026-12-01 are in `docs/reader.md` (contract) and
`docs/spec-edits.md` (edits to apply to the spec). Reader choices still waiting
for a ruling are listed at the end of `docs/reader.md` and in
`Tests/reader/NOTES.md`.

## Log

- 2026-12-01: plan written; Lean 4.36.0 (stable) and elan 4.5.0 installed;
  scaffold builds; reader, testing and solver agents started.
- 2026-12-01: reader (lexer, layout, parser) and shape solver implemented.
  Reader passes the independent corpus 152/152; shape solver 11,416 checks.
- 2026-12-01: reader rules approved (`not` level, prefix operands, braces use
  `:=`, type positions, hole boundaries, layout for `by` and `extern`). Reader
  and corpus revised; corpus now 174/174 (77 golden, 63 accept, 34 reject).
- 2026-12-01: reader touch-ups (`then`/`else`/`=>` open blocks, sibling
  `where`, `\r` and `\0`); desugar pass implemented. Corpora: reader 180/180,
  desugar 53/53.
- 2026-12-03: kernel round 2 pushed; elaborator round 1 implemented
  (`Pirx/Elab`, provisional `core` in `Pirx/Elab/core.pk`). Corpora: reader
  180, desugar 53, resolve 154, kernel 367, elab 359.
- 2026-12-04: direction set: Pirx is the language and the Valence prototype
  becomes a proof search system written in Pirx (track V). Benchmark added:
  `Tests/shelf`, 14 cases, all reference proofs accepted by the kernel.
- 2026-12-04: elaborator round 2 (recursion, `partial`, number patterns) and
  the Lean export implemented, each against an independent corpus.
  Corpora: read 180, desugar 53, resolve 154, kernel 367, elab 682,
  shelf 14, export 392.
- 2026-12-04: operators (elaborator round 3) and the interpreter `pirx run`
  implemented, each against an independent corpus. Corpora: read 180,
  desugar 53, resolve 154, kernel 367, elab 1357, shelf 14, export 392,
  run 767.
- 2026-12-04: imports between modules and the first part of `core` in Pirx
  implemented, each against an independent corpus. Corpora: read 180,
  desugar 53, resolve 154, kernel 367, elab 2403, shelf 14, export 392,
  run 1054.
- 2026-12-04: `core.kernel` (kernel terms as data, the gate as built-ins)
  and `embed` implemented against an independent corpus; the trusted kernel
  files are unchanged. Corpora: read 180, desugar 53, resolve 154,
  kernel 367, elab 2486, shelf 14, export 392, run 1390.
- 2026-12-05: proof search stage 1 written in Pirx (`valence/`, track V
  step 4) against an exact contract, an independent model and an independent
  corpus: 20 of 23 goals found, all accepted by the kernel and Lean. No
  change to the compiler. New corpus: valence 343 programs and 4 driver
  logs. Found on the way: `pirx run` is slow to prepare a structurally
  recursive definition with many parameters (`docs/run.md`).
- 2026-12-05: that slowdown fixed. It was the kernel's level comparison: a
  chain of `imax` on closed levels doubled at every link (`Level.mkIMaxCore`).
  Checked against a direct evaluator on 13,524 levels. Corpora: kernel 368,
  run 1392; all suites pass.
- 2026-12-05: net IR written in Pirx (track V step 5) against an exact
  contract, the lead's model and an independent corpus. A finding of the
  model before the round: the plain translation into the interaction
  calculus is not faithful (`ack`, Church numerals), so functions are lifted
  to references. Both expected logs are matched byte for byte.
  Corpus: valence 795 programs and 6 driver logs. `mat` joins the names a
  definition cannot have.
