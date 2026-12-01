/-
Entailment between size constraints, on top of the core solver.
-/
import Pirx.Shape.Solver

namespace Pirx.Shape

/-- Why no verdict was reached. -/
inductive Unknown where
  /-- Products of variables are involved (rule 4) and, with each product
  treated as an independent unknown, the goal could not be proved; no
  counterexample was found either. Needs an explicit proof or a runtime check. -/
  | nonlinear (atoms : List Atom)
  /-- The goal contains `a - b` and these `b <= a` side conditions are not
  entailed by the hypotheses. -/
  | needs (obligations : List Constraint)
  /-- Some hypotheses contain `a - b` whose side conditions `b <= a` (listed)
  do not follow from the other hypotheses. Those hypotheses were not used,
  and without them the goal could be neither proved nor refuted. -/
  | hypNeeds (obligations : List Constraint)
  /-- The elimination exceeded its size limit. -/
  | limit
  /-- Linear, but outside the complete fragment (see `Pirx/Shape.lean`). -/
  | incomplete
  deriving Repr, BEq, Inhabited

/-- Result of `entails`. -/
inductive Verdict where
  /-- The goal holds for every natural-number assignment satisfying the
  hypotheses. `products` lists the products of variables that occurred (treated
  as opaque atoms, commutativity only); empty for purely linear problems. -/
  | proved (products : List Atom)
  /-- The assignment satisfies every hypothesis and falsifies the goal
  (checked by evaluation; variables not listed are 0). `products` as above. -/
  | refuted (counterexample : Assignment) (products : List Atom)
  | unknown (why : Unknown)
  deriving Repr, BEq, Inhabited

namespace Verdict

def isProved : Verdict → Bool
  | .proved _ => true
  | _ => false

def isRefuted : Verdict → Bool
  | .refuted .. => true
  | _ => false

def isUnknown : Verdict → Bool
  | .unknown _ => true
  | _ => false

private def atomsStr (as : List Atom) : String := ", ".intercalate (as.map atomToString)
private def consStr (cs : List Constraint) : String := ", ".intercalate (cs.map toString)

protected def toString : Verdict → String
  | .proved [] => "proved"
  | .proved as => s!"proved (opaque atoms: {atomsStr as})"
  | .refuted σ as =>
    let cex := ", ".intercalate (σ.map fun (x, v) => s!"{x} = {v}")
    "refuted (" ++ (if σ.isEmpty then "no variables" else cex) ++ ")" ++
      (if as.isEmpty then "" else s!" (opaque atoms: {atomsStr as})")
  | .unknown (.nonlinear as) => s!"unknown: nonlinear ({atomsStr as})"
  | .unknown (.needs cs) => s!"unknown: needs {consStr cs}"
  | .unknown (.hypNeeds cs) => s!"unknown: hypotheses need {consStr cs}"
  | .unknown .limit => "unknown: size limit exceeded"
  | .unknown .incomplete => "unknown: not decided"

instance : ToString Verdict := ⟨Verdict.toString⟩

end Verdict

/-- `hs ⊢ g` over the integers with all atoms `>= 0`; `true` is definitive. -/
def coreProves (hs : List LC) (g : LC) : Bool :=
  g.negate.all fun n => (Solver.solve (n :: hs)).isInfeasible

private def acceptLoop : Nat → List LC → List Constraint → List LC × List Constraint
  | 0, acc, pending => (acc, pending)
  | fuel + 1, acc, pending =>
    let (ok, bad) := pending.partition fun h => h.sides.all fun s => coreProves acc s.toLC
    if ok.isEmpty then (acc, bad) else acceptLoop fuel (acc ++ ok.map (·.toLC)) bad

/-- Split hypotheses into those usable with the integer reading of `-` and
the rest. A hypothesis containing `a - b` is usable only once `b <= a` follows
from hypotheses already accepted (order of the input does not matter).
Returns the accepted hypotheses as integer constraints, and the side
conditions that could not be established. -/
def prepareHyps (hyps : List Constraint) : List LC × List Constraint :=
  let (plain, cond) := hyps.partition (·.sides.isEmpty)
  let (acc, bad) := acceptLoop (cond.length + 1) (plain.map (·.toLC)) cond
  (acc, (bad.flatMap fun h => h.sides.filter fun s => !coreProves acc s.toLC).eraseDups)

private def searchAssign (ok : Assignment → Bool) (bound : Nat) :
    List String → Assignment → Option Assignment
  | [], acc => if ok acc then some acc else none
  | x :: xs, acc => (List.range (bound + 1)).findSome? fun v => searchAssign ok bound xs ((x, v) :: acc)

/-- Largest `b <= 12` with `(b+1)^k <= 20000`, if at least 1. -/
private def searchBound (k : Nat) : Option Nat :=
  ((List.range 13).reverse.find? fun b => b ≥ 1 && (b + 1) ^ k ≤ 20000)

/-- Decide whether `goal` holds for all natural-number assignments satisfying
`hyps`.

* `proved`: sound without exception. Subtraction is natural-number
  subtraction: the goal's `a - b` side conditions must themselves be entailed
  (else `unknown (.needs ..)`), and a hypothesis mentioning `a - b` is used
  only when `b <= a` follows from the other hypotheses.
* `refuted σ`: `σ` makes every hypothesis true (all subtractions defined)
  and the goal false; verified by evaluation before being returned.
* `unknown`: see `Unknown`. -/
def entails (hyps : List Constraint) (goal : Constraint) : Verdict :=
  let (hs, rejected) := prepareHyps hyps
  let unproved := goal.sides.filter fun s => !coreProves hs s.toLC
  if !unproved.isEmpty then .unknown (.needs unproved) else
  let g := goal.toLC
  let prods := ((goal :: hyps).flatMap (·.opaqueAtoms)).eraseDups
  let outcomes := g.negate.map fun n => Solver.solve (n :: hs)
  if outcomes.all (·.isInfeasible) then .proved prods else
  let vars := ((goal :: hyps).flatMap (·.vars)).eraseDups
  let isCex (σ : Assignment) : Bool :=
    hyps.all (fun h => h.eval σ == some true) && goal.eval σ == some false
  let fromModel := outcomes.findSome? fun o =>
    match o with
    | .undecided steps =>
      (Solver.buildModel steps).bind fun val =>
        let σ : Assignment := vars.map fun x => (x, ((List.lookup [x] val).getD 0).toNat)
        if isCex σ then some σ else none
    | _ => none
  let found := match fromModel with
    | some σ => some σ
    | none => (searchBound vars.length).bind fun b => searchAssign isCex b vars.reverse []
  match found with
  | some σ => .refuted σ prods
  | none =>
    if !rejected.isEmpty then .unknown (.hypNeeds rejected)
    else if outcomes.any (·.isLimit) then .unknown .limit
    else if !prods.isEmpty then .unknown (.nonlinear prods)
    else .unknown .incomplete

/-- Check a list of obligations; returns the ones not proved, with verdicts. -/
def checkObligations (hyps : List Constraint) (obs : List Constraint) :
    List (Constraint × Verdict) :=
  obs.filterMap fun ob =>
    let v := entails hyps ob
    if v.isProved then none else some (ob, v)

/-- Drop obligations that follow from the ones before them (and from ℕ alone). -/
def pruneObligations (obs : List Constraint) : List Constraint :=
  obs.foldl (fun kept ob => if (entails kept ob).isProved then kept else kept ++ [ob]) []

end Pirx.Shape
