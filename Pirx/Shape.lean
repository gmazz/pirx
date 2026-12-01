/-
Shape solver (M1 step 1): linear arithmetic over array sizes.
Spec section 4 (index sets, inference rules 3 and 4) and section 5
(shifted indices, slices). Sizes are natural numbers; every variable
ranges over ℕ.

## Public API (namespace `Pirx.Shape`)

Expressions and constraints (`Pirx/Shape/Expr.lean`)
* `SizeExpr`  — `.var`, `.lit`, `.add`, `.sub`, `.mul`; numerals and `+ - *` work.
* `Constraint` — `Constraint.eq/le/lt/ge/gt a b`; `Constraint.eval`.
* `Assignment := List (String × Nat)`; `SizeExpr.eval : Assignment → SizeExpr → Option Nat`
  (`none` when a subtraction underflows).

Normal form (`Pirx/Shape/Linear.lean`)
* `Atom := List String` — a sorted product of variables (`n*m` = `m*n`).
* `Lin` — constant + sorted (atom, coefficient) list; canonical, compare with `==`.
* `linearize : SizeExpr → Lin × List Constraint` — the normal form and the
  side conditions `b <= a` for each `a - b`.
* `SizeExpr.lin`, `SizeExpr.sides`, `SizeExpr.normalize`, `SizeExpr.opaqueAtoms`,
  `Lin.toExpr`, `Lin.isLinear`, `Lin.opaqueAtoms`, `Lin.toString`.

Entailment (`Pirx/Shape/Entail.lean`)
* `entails : List Constraint → Constraint → Verdict`
* `Verdict` — `.proved products | .refuted counterexample products | .unknown why`
* `Unknown` — `.nonlinear atoms | .needs obligations | .hypNeeds obligations | .limit | .incomplete`
* `checkObligations`, `pruneObligations`.

Type-checker helpers (`Pirx/Shape/Helpers.lean`)
* `sliceLength : SizeExpr → Option SliceBound → Option SliceBound → Slice`
* `checkSlice : List Constraint → SizeExpr → Option SliceBound → Option SliceBound → Except (List (Constraint × Verdict)) Slice`
* `shiftedRange : List Constraint → List Access → RangeResult`
* `shapesEqual : List Constraint → List SizeExpr → List SizeExpr → ShapeVerdict`

## Semantics

`entails hyps goal = .proved _` means: for every assignment of naturals to
the variables under which all hypotheses hold, the goal holds. This is the
soundness guarantee and has no exceptions.

Subtraction is natural-number subtraction and `a - b` is meaningful only
when `b <= a`. The solver works with integer subtraction and makes up the
difference with side conditions:
* in the goal, each `b <= a` must be entailed by the hypotheses, otherwise
  the verdict is `.unknown (.needs [...])`;
* a hypothesis containing `a - b` is used only if `b <= a` follows from the
  other hypotheses; otherwise it is ignored for proving, and if nothing can
  then be concluded the verdict is `.unknown (.hypNeeds [...])`.
So `proved` is correct whether an underflowing subtraction is read as
undefined or as truncating to 0.

`.refuted σ _` is returned only after evaluating the original constraints
at `σ`: every hypothesis is true with all subtractions defined, the goal is
false.

## Method

Refutation: `hyps ∧ ¬goal` is shown to have no integer solution with all
unknowns `>= 0` (`¬(a = b)` splits into `a < b` and `a > b`).
1. Each constraint is normalized to `lin = 0` or `lin >= 0` over integer
   polynomials. Products of variables (rule 4) become opaque atoms: each
   distinct sorted product is one extra unknown `>= 0`.
2. Integer normalization: an equality whose coefficient gcd does not divide
   its constant is contradictory; inequalities are divided by the gcd with
   the constant rounded down (`2*x <= 3` becomes `x <= 1`).
3. Equalities are eliminated exactly: by substitution when some coefficient
   is ±1, otherwise by the Omega test's coefficient-reduction step (a fresh
   integer unknown is introduced until a unit coefficient appears). Pairs
   `l >= 0`, `-l >= 0` are turned back into equalities.
4. Fourier–Motzkin elimination of the remaining unknowns, re-normalizing as
   in step 2 after every step. A derived `c >= 0` with `c < 0` is the proof.
Work is bounded (fuel linear in the number of unknowns, at most
`Solver.maxConstraints` inequalities); beyond that the verdict is
`.unknown .limit`.
Counterexamples come from back-substitution through the elimination trace,
then from a bounded enumeration (values up to 12, at most 20000 points);
both are checked by evaluation.

## Incompleteness (documented; never affects soundness of `proved`)

* Nonlinear: an opaque atom is unrelated to its factors. Only facts that
  hold for an arbitrary natural in its place are proved (`n*m = m*n`,
  `n*m + 1 > n*m`); `m >= 1 ⊢ n*m >= n` is `.unknown (.nonlinear _)`.
* Integers: equalities are handled exactly, but inequalities only get the
  rational relaxation plus gcd tightening after each FM step. There is no
  dark shadow and no case splitting, so a system of inequalities that is
  infeasible over ℤ while its tightened real shadow is not empty gives
  `.unknown .incomplete` instead of `proved` (example in the tests:
  `27 <= 11x + 13y <= 45`, `-10 <= 7x - 9y <= 4`).
* Refutation needs a counterexample that the back-substitution or the small
  enumeration finds; a false goal whose counterexamples are all large and
  missed by back-substitution gives `unknown`.
* Hypotheses are conjunctions of `=`, `<=`, `<`, `>=`, `>` only (no
  disjunction, no `≠`).
-/
import Pirx.Shape.Expr
import Pirx.Shape.Linear
import Pirx.Shape.Solver
import Pirx.Shape.Entail
import Pirx.Shape.Helpers
