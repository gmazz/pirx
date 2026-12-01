/-
Core decision procedure: infeasibility of a conjunction of integer linear
constraints over atoms. Used by refutation: `hyps ⊢ goal` is proved when
`hyps ∧ ¬goal` is infeasible.

Method: integer normalization (gcd test on equalities, gcd division with
floor tightening on inequalities), exact elimination of equalities (by
substitution when a coefficient is ±1, otherwise by the Omega test's
coefficient-reduction step), then Fourier–Motzkin elimination. FM computes the real
shadow, tightened to integers after every step. An `infeasible` answer is
always correct over ℤ (real shadow empty implies no integer point). An `undecided`
answer does NOT mean the system has an integer solution; callers must verify
any model they build from it.
-/
import Pirx.Shape.Linear

namespace Pirx.Shape

/-- Internal constraint on a linear form: `lin = 0` or `lin >= 0`. -/
structure LC where
  lin : Lin
  isEq : Bool
  deriving BEq, Repr, Inhabited

/-- Integer reading of a constraint (subtraction side conditions ignored). -/
def Constraint.toLC (c : Constraint) : LC :=
  let a := c.lhs.lin
  let b := c.rhs.lin
  match c.rel with
  | .eq => ⟨a.sub b, true⟩
  | .le => ⟨b.sub a, false⟩
  | .lt => ⟨(b.sub a).add (.ofConst (-1)), false⟩
  | .ge => ⟨a.sub b, false⟩
  | .gt => ⟨(a.sub b).add (.ofConst (-1)), false⟩

/-- Side conditions `b <= a` for every `a - b` in the constraint. -/
def Constraint.sides (c : Constraint) : List Constraint :=
  (c.lhs.sides ++ c.rhs.sides).eraseDups

def Constraint.opaqueAtoms (c : Constraint) : List Atom :=
  (c.lhs.opaqueAtoms ++ c.rhs.opaqueAtoms).eraseDups

/-- Negation over ℤ as a disjunction of constraints. -/
def LC.negate (c : LC) : List LC :=
  if c.isEq then
    [⟨c.lin.add (.ofConst (-1)), false⟩, ⟨c.lin.neg.add (.ofConst (-1)), false⟩]
  else
    [⟨c.lin.neg.add (.ofConst (-1)), false⟩]

namespace Solver

/-- Upper bound on the number of inequalities kept during elimination. -/
def maxConstraints : Nat := 4000

inductive Norm where
  | triv | contra | keep (l : Lin)

private def coefGcd (l : Lin) : Int :=
  Int.ofNat (l.terms.foldl (fun g (_, c) => Nat.gcd g c.natAbs) 0)

/-- Normalize `l >= 0`: divide by the gcd of the coefficients and round the
constant down (valid over ℤ: `g*t + c >= 0` iff `t + floor(c/g) >= 0`). -/
def normGe (l : Lin) : Norm :=
  if l.terms.isEmpty then (if l.const ≥ 0 then .triv else .contra)
  else
    let g := coefGcd l
    .keep { const := l.const.ediv g, terms := l.terms.map fun (a, c) => (a, c.ediv g) }

/-- Normalize `l = 0`: no integer solution unless the gcd divides the constant. -/
def normEq (l : Lin) : Norm :=
  if l.terms.isEmpty then (if l.const == 0 then .triv else .contra)
  else
    let g := coefGcd l
    if l.const.emod g != 0 then .contra
    else
      let l' : Lin := { const := l.const.ediv g, terms := l.terms.map fun (a, c) => (a, c.ediv g) }
      match l'.terms with
      | (_, c) :: _ => .keep (if c < 0 then l'.neg else l')
      | [] => .keep l'

private def normList (f : Lin → Norm) (ls : List Lin) : Option (List Lin) :=
  ls.foldlM (fun acc l =>
    match f l with
    | .triv => some acc
    | .contra => none
    | .keep l => some (l :: acc)) []

/-- Among inequalities with identical terms keep only the strongest. -/
private def tighten (ls : List Lin) : List Lin :=
  ls.foldl (fun acc l =>
    if acc.any (fun m => m.terms == l.terms && m.const ≤ l.const) then acc
    else l :: acc.filter (fun m => m.terms != l.terms)) []

private def unitTerm? (l : Lin) : Option (Atom × Int) :=
  l.terms.find? fun (_, c) => c == 1 || c == -1

/-- A pair `l >= 0`, `-l >= 0` whose equality `l = 0` has a unit coefficient. -/
private def findPromotable (ges : List Lin) : Option (Lin × Lin) :=
  ges.findSome? fun l =>
    if (unitTerm? l).isSome && ges.contains l.neg then some (l, l.neg) else none

/-- One elimination step, recorded for model reconstruction. -/
inductive Step where
  /-- `x` was replaced by `e` using an equality. -/
  | subst (x : Atom) (e : Lin)
  /-- `x` was eliminated by FM; `bounds` are all inequalities that mentioned it. -/
  | fm (x : Atom) (bounds : List Lin)

inductive Outcome where
  /-- No integer solution. Always correct. -/
  | infeasible
  /-- No contradiction found. Steps are listed most recent first. -/
  | undecided (steps : List Step)
  /-- Work limit exceeded. -/
  | limit

def Outcome.isInfeasible : Outcome → Bool
  | .infeasible => true
  | _ => false

def Outcome.isLimit : Outcome → Bool
  | .limit => true
  | _ => false

private def pickVar (ges : List Lin) (vars : List Atom) : Option Atom :=
  let score (x : Atom) : Nat :=
    (ges.filter (·.coeff x > 0)).length * (ges.filter (·.coeff x < 0)).length
  (vars.foldl (fun (best : Option (Atom × Nat)) x =>
    let s := score x
    match best with
    | none => some (x, s)
    | some (_, bs) => if s < bs then some (x, s) else best) none).map (·.1)

/-- Symmetric remainder: the `r ≡ a (mod m)` with `-m/2 <= r < m/2`. -/
private def modHat (a m : Int) : Int :=
  let r := a.emod m
  if 2 * r < m then r else r - m

/-- Omega-test step for an equality `e = 0` with no unit coefficient
(Pugh 1991, section 2.2). Let `a_k` be a coefficient of least magnitude and
`m = |a_k| + 1`. Reducing `e` modulo `m` with symmetric remainders gives a
linear form `ê` with `ê ≡ e (mod m)` whose coefficient of `x_k` is `u = ±1`.
Every integer solution of `e = 0` therefore has an integer `σ` with
`m*σ = ê`, which can be solved for `x_k`. Returns `x_k` and its definition
in terms of a fresh unknown `σ` (an integer of either sign, named after
`fresh`). Substituting it keeps the system equisatisfiable over ℤ and
shrinks the coefficients of `e`. -/
private def omegaDef (e : Lin) (fresh : Nat) : Option (Atom × Lin) :=
  match e.terms with
  | [] => none
  | t :: ts =>
    let (x, a) := ts.foldl (fun (best : Atom × Int) (c : Atom × Int) =>
      if c.2.natAbs < best.2.natAbs then c else best) t
    let m : Int := Int.ofNat a.natAbs + 1
    let u := modHat a m
    if u != 1 && u != -1 then none
    else
      let sigma : Atom := [s!"%{fresh}"]
      -- m*σ - (ê without its x_k term)
      let rhs : Lin := e.terms.foldl (fun acc (b, c) =>
        if b == x then acc else acc.addMono b (-(modHat c m)))
        { const := -(modHat e.const m), terms := [(sigma, m)] }
      some (x, rhs.scale u)

/-- Elimination loop. `fuel` bounds the number of rounds; every round removes
an unknown or shrinks the coefficients of an equality. -/
def solveAux : Nat → List Lin → List Lin → List Step → Outcome
  | 0, _, _, _ => .limit
  | fuel + 1, eqs, ges, steps =>
    match normList normEq eqs, normList normGe ges with
    | some eqs, some ges =>
      let ges := tighten ges
      match eqs with
      | e :: rest =>
        match unitTerm? e with
        | some (x, c) =>
          -- c*x + r = 0 with c = ±1, so x = -r/c
          let r := e.remove x
          let d := if c == 1 then r.neg else r
          solveAux fuel (rest.map (·.subst x d)) (ges.map (·.subst x d)) (.subst x d :: steps)
        | none =>
          match omegaDef e steps.length with
          | some (x, d) =>
            solveAux fuel (eqs.map (·.subst x d)) (ges.map (·.subst x d)) (.subst x d :: steps)
          | none =>
            -- not reachable for a normalized equality; kept as a sound fallback
            solveAux fuel rest (e :: e.neg :: ges) steps
      | [] =>
        match findPromotable ges with
        | some (l, m) =>
          solveAux fuel [l] (ges.filter fun g => g != l && g != m) steps
        | none =>
          match pickVar ges (ges.flatMap Lin.atoms).eraseDups with
          | none => .undecided steps
          | some x =>
            let lowers := ges.filter (·.coeff x > 0)
            let uppers := ges.filter (·.coeff x < 0)
            let rest := ges.filter (·.coeff x == 0)
            if lowers.length * uppers.length + rest.length > maxConstraints then .limit
            else
              -- lower: a*x + L >= 0 (a > 0); upper: -b*x + U >= 0 (b > 0);
              -- together they imply a*U + b*L >= 0
              let combos := lowers.flatMap fun lo => uppers.map fun up =>
                (up.scale (lo.coeff x)).add (lo.scale (-(up.coeff x)))
              solveAux fuel [] (rest ++ combos) (.fm x (lowers ++ uppers) :: steps)
    | _, _ => .infeasible

/-- Is the conjunction of `cs`, with every atom additionally `>= 0`, free of
integer solutions? `infeasible` is definitive; `undecided` and `limit` are not. -/
def solve (cs : List LC) : Outcome :=
  let atoms := (cs.flatMap (·.lin.atoms)).eraseDups
  let eqs := (cs.filter (·.isEq)).map (·.lin)
  let ges := (cs.filter (!·.isEq)).map (·.lin) ++
    atoms.map (fun a => ({ terms := [(a, 1)] } : Lin))
  solveAux (4 * atoms.length + 100 * eqs.length + 20) eqs ges []

/-- Try to read an integer valuation of the atoms off the elimination trace
by back-substitution (smallest admissible value for each unknown). The result
is a candidate only; it is exact when every FM step was exact, and must be
checked by the caller in any case. -/
def buildModel (steps : List Step) : Option (List (Atom × Int)) :=
  steps.foldlM (fun (val : List (Atom × Int)) step =>
    match step with
    | .subst x e => some ((x, e.eval val) :: val)
    | .fm x bounds =>
      let (lo, hi) := bounds.foldl (fun (acc : Option Int × Option Int) b =>
        let a : Int := b.coeff x
        let r : Int := (b.remove x).eval val
        if a > 0 then
          let v : Int := -(r.ediv a)
          (some (match acc.1 with | some l => max l v | none => v), acc.2)
        else
          let v : Int := r.ediv (-a)
          (acc.1, some (match acc.2 with | some h => min h v | none => v))) (none, none)
      let v : Int := match lo, hi with
        | some l, _ => l
        | none, some h => h
        | none, none => 0
      match hi with
      | some h => if v ≤ h then some ((x, v) :: val) else none
      | none => some ((x, v) :: val)) []

end Solver

end Pirx.Shape
