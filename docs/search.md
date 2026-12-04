# Proof search, stage 1 (track V step 4): draft contract

Status: **draft for review**. Nothing is implemented. Working name of the
system: "Valence"; its code lives in the directory `valence/` until a name is
chosen.

The system is a Pirx program. It takes goals (propositions over a shelf of
checked declarations), searches for proof terms, has the kernel check what it
finds (`core.kernel`, `docs/core-kernel.md`), and puts each proved goal on the
shelf, where later searches can use it. Stage 1 works on trees, one candidate
at a time. It repeats the experiment of the Valence v0.1 prototype on the
Pirx kernel, with the benchmark of `Tests/shelf`.

The hypothesis under test: **a growing shelf of checked theorems makes the
search for new proofs cheaper.** The search is kept simple on purpose, so
that a speedup comes from the shelf and not from heuristics.

## What stage 1 is and is not

In: a shelf with its bookkeeping; a goal-directed search with five kinds of
move; an order by cost; a node budget; the kernel as the only gate; a run
log; export of every proof to `pirx kernel` and to Lean.

Not in (later steps of track V): the interaction net, superposed search,
library learning, a learned guide. Also out: inventing lemmas (a goal is
proved only from what is on the shelf), rewriting under binders, matching
that needs more than first-order patterns.

## Vocabulary

- **Term**: `kernel.Term`, de Bruijn indices.
- **Goal**: a context (`List Term`, nearest variable first, as in
  `core.kernel`) and a proposition in that context. A top-level goal has an
  empty context and a name.
- **Shelf**: a `kernel.Env` together with one record per entry.
- **Move**: one step that turns a goal into a proof with zero or more
  sub-goals left to prove.
- **Cost** of a proof: the number of moves in it. Using a shelf entry is one
  move, whatever it cost to find. This is what makes the shelf matter.
- **Node**: one goal handed to the move generator. "Nodes explored" counts
  them over a whole search.

## The shelf

| Field of an entry | Meaning |
| --- | --- |
| `name` | the constant's name in the environment |
| `statement` | its type |
| `proof` | its value (absent for inductive types and their parts) |
| `origin` | `Seed` (loaded from a text) or `Found` (proved by search) |
| `cost` | moves in the proof; 0 for seeds |
| `size` | nodes of the proof term |
| `uses` | names of the shelf entries the proof mentions |
| `used_by` | how many later proofs use it (the reuse metric) |
| `hash` | `kernel.hash` of statement and proof together: the entry's content address |

- `shelf.seed (text: str) : Result str Shelf` loads a kernel text; every
  constant it declares becomes a `Seed` entry.
- `shelf.admit (name, statement, proof, cost, s) : Result str Shelf` calls
  `kernel.add_def`. **Nothing enters the shelf any other way**, so nothing
  enters unchecked.
- Two entries with the same hash are the same entry: admitting a proof whose
  hash is already on the shelf is refused.
- The seed shelf is `Tests/shelf/src/seed.pk`: definitions only (`add`,
  `mul`, `pred`, lists) and the equality helpers `cong`, `sym`, `trans`.

## Moves

For a goal with context `ctx` and proposition `P`, after `P` is brought to
weak head normal form:

| Move | Applies when | Sub-goals | Proof built |
| --- | --- | --- | --- |
| `intro` | `P` is `Pi A B` | `B` in the context extended by `A` | `Lam A p` |
| `refl` | `P` is `Eq A a b` and the kernel finds `a` and `b` equal | none | `Eq.refl A a` |
| `apply NAME` | a hypothesis in `ctx`, or a shelf entry, whose statement after its leading `Pi`s matches `P` | one for each argument that matching does not fix (they must be propositions) | the hypothesis or entry applied to its arguments |
| `rewrite NAME` | `P` is `Eq A a b`, not closed by `refl`; `NAME` is a hypothesis or shelf entry stating `Eq T l r`; `l` (or `r`, for the reversed direction) matches a sub-term of the normal form of `a` or of `b` | `Eq A a2 b` or `Eq A a b2`, with the matched sub-term replaced | by `cong`, `trans` and `sym` from the shelf (below) |
| `induction i` | variable `i` of `ctx` has an inductive type (`Nat`, `List A`) and no later hypothesis mentions it | one for each constructor, with the induction hypotheses added to the context | the type's recursor with the goal as motive |

- **Order of moves** for one goal: `intro` alone when it applies; otherwise
  `refl`, then `apply`, then `rewrite`, then `induction`. Inside a kind:
  hypotheses before shelf entries, the nearest hypothesis first, shelf
  entries in shelf order. This is the "stuck gate repair" of the prototype:
  when `refl` fails, lemmas that bridge the two sides are tried before a new
  induction.
- **Matching** is first-order and syntactic on normal forms: the variables
  bound by the entry's leading `Pi`s are the pattern variables, each must be
  fixed by the match, and nothing under a binder is matched. A number
  literal matches as the `Nat.zero` / `Nat.succ` term it stands for.
- **`rewrite` replaces every occurrence** of the matched instance on the
  chosen side. An equation whose two sides are equal for the kernel is
  never used. Each (entry, direction, side, instance) is one move.
- **Proof of a rewrite.** With `h : Eq T l r` and `C` the side with a hole
  (`fn z: ...`), rewriting the left side builds
  `trans A a a2 b (cong T A C l r h) p` and rewriting the right side builds
  `trans A a b2 b p (sym A b b2 (cong T A C l r h))`, where `p` proves the
  sub-goal. The reversed direction puts `sym` around `h`. The three helpers
  are looked up on the shelf by these names; a shelf without them has no
  `rewrite` move.
- **Universe levels** of `Eq`, `Eq.refl` and the recursors are computed with
  `kernel.infer`; the benchmark needs only level 1 for `Eq` and motives in
  `Prop`.

The move generator is one function, `moves.of (goal, shelf) : List Step`. A
step carries a label (the texts of the first column, with the entry's name,
the direction and the side for a rewrite), its sub-goals and the function
that builds the proof from the sub-proofs. The strategy below is the only
caller. A later stage replaces the strategy (fusing candidates into one
superposed term) and keeps the moves.

## Strategy

`engine.prove (budget: nat, goal: Goal, shelf: Shelf) : Outcome`

- Iterative deepening on cost: all proofs of cost 1, then 2, and so on, each
  round depth-first in the order of moves above. The first proof found
  therefore has the smallest cost.
- It stops with `Found` at the first proof, with `Exhausted` when no move is
  left at any cost, and with `OutOfBudget` when `budget` nodes are spent.
- **The gate.** A proof is `Found` only after `kernel.check` accepted the
  whole term against the goal. If the kernel refuses an assembled term, that
  is a bug in a move: the run log records `gate refused`, with the term, and
  the search goes on as if that branch had failed.
- The outcome carries the proof, its cost, the nodes explored and the labels
  of the moves, in order.

## Running goals

`engine.run (budget, goals: List (str, Term), shelf) : (Shelf, List Report)`
proves the goals in order; each proved goal is admitted to the shelf before
the next one starts, and `used_by` of the entries its proof mentions goes up.

The run log is text, one block per goal:

```
goal zero_add
  statement (pi (x0 Nat) ((@ Eq 1) Nat (add Nat.zero x0) x0))
  result found
  cost 5
  nodes 12
  size 61
  uses cong trans
  moves intro; induction 0; refl; rewrite #0 left; refl
  theorem (theorem zero_add () (pi (x0 Nat) ...) (fn (x0 Nat) ...))
```

`result` is `found`, `exhausted` or `out of budget`; the lines after `nodes`
appear only for `found`. Terms are printed by `kernel.show`. The numbers in
this example are illustrative. There is no clock inside a Pirx program yet,
so times are measured by the harness.

Drivers (root files in `valence/`, each a `main : str`):

| Driver | Does |
| --- | --- |
| `tier1.px` | seed shelf, then the six goals of tier 1 in the order of `Tests/shelf/src/goals.pk` |
| `ablation.px` | `add_comm` twice from the seed shelf: once after `zero_add` and `succ_add` were found, once on the seeds alone; prints both blocks and the ratio of nodes |
| `tiers.px` | all 23 goals in order, as one curriculum |
| `false.px` | statements that are false or unprovable from the seeds |

`valence/verify.sh LOG` takes the `theorem` lines of a log, puts the seed
text before them, and runs `pirx kernel` and then `pirx export-lean` with
Lean on the result. Both must accept every theorem.

## What must hold

Required for the stage to count as done:

1. `zero_add` is found from the seed shelf alone.
2. `succ_add` is found, and then `add_comm` with both on the shelf; its proof
   uses both.
3. The ablation runs and reports its numbers: `add_comm` on the seeds alone
   either takes more nodes, or runs out of the same budget.
4. All six goals of tier 1 are found in one run of `tier1.px`.
5. Every theorem of every log passes `verify.sh`: the Pirx kernel and Lean.
6. No statement of `false.px` is ever reported as found.
7. The same driver gives the same log on every run.

Measured and reported, not required (this is the experiment's data): which of
the 17 goals of tiers 2 and 3 are found within the budget, the cost and nodes
of each, how often each shelf entry is used, and the wall time. The reference
proofs of `Tests/shelf/src/proofs.pk` give the sizes to compare with. Goals
that need a lemma the shelf does not hold (`succ_inj`, the cancellation laws,
the five open goals) are expected to fail in this stage.

Targets to be adjusted after the first measurements: budget 20,000 nodes per
goal; the tier 1 run within 60 seconds on the development machine.

Signals that the hypothesis holds: later proofs use earlier entries
(`used_by` above 0 for `zero_add`, `succ_add`); nodes per goal grow slowly
along the curriculum; `add_comm` takes far fewer nodes with the shelf than
without.

## Modules and tests

| Module | Holds |
| --- | --- |
| `valence/terms.px` | `size`, shifting and substitution, replacing a sub-term, first-order matching, normal forms through the kernel |
| `valence/shelf.px` | the shelf and its bookkeeping |
| `valence/moves.px` | the five moves |
| `valence/engine.px` | the strategy, the run loop, the log |

The independent tester works from this file: unit tests for the functions of
`terms` and `shelf` (their exact signatures are fixed in the final version of
this contract), tests of `moves.of` on given goals (which labels appear, in
which order, with which sub-goals), tests of `engine.prove` on small goals
with a known smallest cost, the required properties above, and `verify.sh`
on every log. Cases live in `Tests/valence/`.

## Decisions to confirm before work starts

S1. Cost is the number of moves, and a shelf entry costs one move. (The
    prototype counted term size; with the explicit arguments of `cong` and
    `trans` on this kernel, term size would mostly measure bookkeeping.)
S2. The five moves above, with `rewrite` as the repair of a failed `refl`.
    Search does not invent lemmas.
S3. Iterative deepening, deterministic order, a node budget.
S4. The ablation may end in "out of budget"; that outcome counts as a result.
S5. Tiers 2 and 3 are measured, not required.
S6. The log format, and `verify.sh` as the path to the Pirx kernel and Lean.
S7. The code lives in `valence/` until the system has its name.
