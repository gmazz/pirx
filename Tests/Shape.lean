/- Shape solver tests. Run: `lake build shape-test && .lake/build/bin/shape-test`. -/
import Pirx.Shape

open Pirx.Shape

namespace ShapeTest

def n : SizeExpr := .var "n"
def m : SizeExpr := .var "m"
def k : SizeExpr := .var "k"
def x : SizeExpr := .var "x"
def y : SizeExpr := .var "y"
def z : SizeExpr := .var "z"
def lo : SizeExpr := .var "lo"
def hi : SizeExpr := .var "hi"

abbrev C := Constraint

/-- (passed, failed) -/
abbrev Counter := IO.Ref (Nat × Nat)

def check (r : Counter) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then r.modify fun (p, f) => (p + 1, f)
  else
    r.modify fun (p, f) => (p, f + 1)
    IO.println s!"FAIL {name}{if detail.isEmpty then "" else ": " ++ detail}"

/-- A refuted verdict whose counterexample really satisfies hyps and falsifies goal. -/
def validRefutation (hyps : List C) (goal : C) : Verdict → Bool
  | .refuted σ _ => hyps.all (fun h => h.eval σ == some true) && goal.eval σ == some false
  | _ => false

def expectProved (r : Counter) (name : String) (hyps : List C) (goal : C) : IO Unit :=
  let v := entails hyps goal
  check r name v.isProved s!"expected proved, got {v}"

def expectRefuted (r : Counter) (name : String) (hyps : List C) (goal : C) : IO Unit :=
  let v := entails hyps goal
  check r name (validRefutation hyps goal v) s!"expected refuted with a valid counterexample, got {v}"

def expectVerdict (r : Counter) (name : String) (hyps : List C) (goal : C) (want : Verdict) : IO Unit :=
  let v := entails hyps goal
  check r name (v == want) s!"expected {want}, got {v}"

def expectStr (r : Counter) (name : String) (got want : String) : IO Unit :=
  check r name (got == want) s!"expected \"{want}\", got \"{got}\""

/-! ## Normalization -/

def testNormalization (r : Counter) : IO Unit := do
  expectStr r "norm n+1+n" (n + 1 + n).lin.toString "2*n + 1"
  check r "norm n+1+n = 2*n+1" ((n + 1 + n).lin == (2 * n + 1).lin)
  expectStr r "norm n+1+n as expr" (n + 1 + n).normalize.toString "2 * n + 1"
  check r "norm (n+1)-1 = n" (((n + 1) - 1).lin == n.lin)
  check r "norm (n+1)-1 side condition" (((n + 1) - 1).sides == [Constraint.le 1 (n + 1)])
  expectStr r "norm 2*(n+3)" (2 * (n + 3)).lin.toString "2*n + 6"
  check r "norm 2*(n+3) = 2*n+6" ((2 * (n + 3)).lin == (2 * n + 6).lin)
  check r "norm (n+3)*2 = 2*n+6" (((n + 3) * 2).lin == (2 * n + 6).lin)
  expectStr r "norm n-n" (n - n).lin.toString "0"
  expectStr r "norm n-1" (n - 1).normalize.toString "n - 1"
  check r "norm commutes" ((n + m + 2).lin == (1 + m + 1 + n).lin)
  check r "norm distinct" ((n + 1).lin != (n + 2).lin)
  check r "norm linear" (2 * (n + 3)).lin.isLinear
  check r "norm no side conditions" ((2 * (n + 3)).sides.isEmpty)
  check r "norm nested sub sides"
    ((n - (m - k)).sides == [Constraint.le k m, Constraint.le (m - k) n])
  -- nonlinear products are canonical opaque atoms
  check r "norm n*m nonlinear" (!(n * m).lin.isLinear)
  check r "norm n*m = m*n" ((n * m).lin == (m * n).lin)
  check r "norm n*m atoms" ((n * m).lin.opaqueAtoms == [["m", "n"]])
  check r "norm n*m != n+m" ((n * m).lin != (n + m).lin)
  expectStr r "norm (n+1)*(m+1)" ((n + 1) * (m + 1)).lin.toString "m + m*n + n + 1"
  check r "norm n*2 linear" (n * 2).lin.isLinear
  check r "norm (n*m)-(m*n) reports atoms" ((n * m - m * n).opaqueAtoms == [["m", "n"]])

/-! ## Entailment -/

def testEntailment (r : Counter) : IO Unit := do
  -- proved
  expectVerdict r "ent n+1 > n" [] (Constraint.gt (n + 1) n) (.proved [])
  expectProved r "ent n >= 0" [] (Constraint.ge n 0)
  expectProved r "ent transitivity" [Constraint.eq n m, Constraint.eq m k] (Constraint.eq n k)
  expectProved r "ent antisymmetry" [Constraint.le n m, Constraint.le m n] (Constraint.eq n m)
  expectProved r "ent le chain" [Constraint.le n m, Constraint.lt m k] (Constraint.le (n + 1) k)
  expectProved r "ent sum" [Constraint.eq (n + m) 10, Constraint.eq n 4] (Constraint.eq m 6)
  expectProved r "ent 2n+1 = n+1+n" [] (Constraint.eq (2 * n + 1) (n + 1 + n))
  expectProved r "ent subst" [Constraint.eq m (n + 1), Constraint.eq k (2 * m)] (Constraint.eq k (2 * n + 2))
  expectProved r "ent inconsistent hyps" [Constraint.lt n m, Constraint.lt m n] (Constraint.eq 0 1)
  expectProved r "ent ge sugar" [Constraint.ge n 3] (Constraint.gt n 2)
  -- refuted
  expectRefuted r "ent n = m" [] (Constraint.eq n m)
  expectRefuted r "ent n <= m |- n < m" [Constraint.le n m] (Constraint.lt n m)
  expectRefuted r "ent n >= 1" [] (Constraint.ge n 1)
  expectRefuted r "ent n = 4 |- n = 5" [Constraint.eq n 4] (Constraint.eq n 5)
  expectVerdict r "ent n = 4 |- n = 5 cex" [Constraint.eq n 4] (Constraint.eq n 5) (.refuted [("n", 4)] [])
  expectVerdict r "ent 4 = 5" [] (Constraint.eq 4 5) (.refuted [] [])
  expectRefuted r "ent n+m = 10 |- n = 4" [Constraint.eq (n + m) 10] (Constraint.eq n 4)
  expectRefuted r "ent large cex" [Constraint.ge n 100] (Constraint.ge n 101)
  expectRefuted r "ent 3 vars" [Constraint.le n m, Constraint.le m k] (Constraint.lt n k)
  -- integer vs rational
  expectProved r "int 2x = 2y+1 has no solution" [Constraint.eq (2 * x) (2 * y + 1)] (Constraint.eq 0 1)
  expectRefuted r "int 2x = 2y+1 not valid" [] (Constraint.eq (2 * x) (2 * y + 1))
  expectProved r "int 2x <= 3 |- x <= 1" [Constraint.le (2 * x) 3] (Constraint.le x 1)
  expectRefuted r "int 2x <= 3 |- x <= 0" [Constraint.le (2 * x) 3] (Constraint.le x 0)
  expectProved r "int 3x >= 4 |- x >= 2" [Constraint.ge (3 * x) 4] (Constraint.ge x 2)
  expectProved r "int 2x >= 1 |- x >= 1" [Constraint.ge (2 * x) 1] (Constraint.ge x 1)
  expectProved r "int 2x+2y = 3 has no solution" [Constraint.eq (2 * x + 2 * y) 3] (Constraint.eq 0 1)
  expectProved r "int 3x = 2y, y <= 1 |- y = 0" [Constraint.eq (3 * x) (2 * y), Constraint.le y 1] (Constraint.eq y 0)
  expectProved r "int 2x < 2y |- x + 1 <= y" [Constraint.lt (2 * x) (2 * y)] (Constraint.le (x + 1) y)
  expectProved r "int 4 <= 3x <= 5 has no solution" [Constraint.le 4 (3 * x), Constraint.le (3 * x) 5] (Constraint.eq 0 1)
  -- equalities without a unit coefficient (Omega-style elimination)
  expectProved r "int 2x+3y = 6, 2y <= 3x+1 |- x >= 2"
    [Constraint.eq (2 * x + 3 * y) 6, Constraint.le (2 * y) (3 * x + 1)] (Constraint.ge x 2)
  expectProved r "int 3x = 2y, x+y <= 4 |- x = 0" [Constraint.eq (3 * x) (2 * y), Constraint.le (x + y) 4] (Constraint.eq x 0)
  expectRefuted r "int 3x = 2y |- x + y = 7" [Constraint.eq (3 * x) (2 * y)] (Constraint.eq (x + y) 7)
  expectProved r "int 6x + 10y = 15z + 1 |- x + y + z >= 3"
    [Constraint.eq (6 * x + 10 * y) (15 * z + 1)] (Constraint.ge (x + y + z) 3)
  expectRefuted r "int 6x + 10y = 15z + 1 |- x + y + z >= 4"
    [Constraint.eq (6 * x + 10 * y) (15 * z + 1)] (Constraint.ge (x + y + z) 4)
  -- documented incompleteness: no integer solution, but the tightened real
  -- shadow is not empty (Pugh's example). Must not be refuted; `unknown` is
  -- the documented answer.
  let pugh := [Constraint.le 27 (11 * x + 13 * y), Constraint.le (11 * x + 13 * y) 45,
               Constraint.le (7 * x) (9 * y + 4), Constraint.le (9 * y) (7 * x + 10)]
  expectVerdict r "int Pugh example is unknown" pugh (Constraint.eq 0 1) (.unknown .incomplete)

/-! ## Subtraction side conditions -/

def testSubtraction (r : Counter) : IO Unit := do
  expectVerdict r "sub goal needs k <= n" [] (Constraint.le (n - k) n) (.unknown (.needs [Constraint.le k n]))
  expectProved r "sub goal with k <= n" [Constraint.le k n] (Constraint.le (n - k) n)
  expectProved r "sub (n-k)+k = n" [Constraint.le k n] (Constraint.eq ((n - k) + k) n)
  expectProved r "sub (n+1)-1 = n" [] (Constraint.eq ((n + 1) - 1) n)
  expectVerdict r "sub (n-1)+1 = n needs 1 <= n" [] (Constraint.eq ((n - 1) + 1) n)
    (.unknown (.needs [Constraint.le 1 n]))
  expectProved r "sub (n-1)+1 = n with n >= 1" [Constraint.ge n 1] (Constraint.eq ((n - 1) + 1) n)
  expectVerdict r "sub hyp needs 1 <= n" [Constraint.eq m (n - 1)] (Constraint.lt m n)
    (.unknown (.hypNeeds [Constraint.le 1 n]))
  expectProved r "sub hyp justified" [Constraint.le 1 n, Constraint.eq m (n - 1)] (Constraint.lt m n)
  expectProved r "sub hyp justified, other order" [Constraint.eq m (n - 1), Constraint.le 1 n] (Constraint.lt m n)
  expectProved r "sub hyp chain" [Constraint.eq k (m - 1), Constraint.eq m (n - 1), Constraint.ge n 2] (Constraint.eq (k + 2) n)
  expectRefuted r "sub hyp refuted" [Constraint.eq m (n - 1)] (Constraint.le m 5)
  -- with truncating subtraction n=0, k=1 satisfies the hypothesis; must not be proved
  let v := entails [Constraint.eq (n - k) 0] (Constraint.eq n k)
  check r "sub truncation trap not proved" (!v.isProved) s!"got {v}"
  expectVerdict r "sub truncation trap verdict" [Constraint.eq (n - k) 0] (Constraint.eq n k)
    (.unknown (.hypNeeds [Constraint.le k n]))
  expectProved r "sub truncation trap with k <= n" [Constraint.le k n, Constraint.eq (n - k) 0] (Constraint.eq n k)
  check r "sub eval underflow" ((n - k).eval [("n", 1), ("k", 2)] == none)
  check r "sub eval ok" ((n - k).eval [("n", 5), ("k", 2)] == some 3)

/-! ## Nonlinear (rule 4) -/

def testNonlinear (r : Counter) : IO Unit := do
  let nm : List Atom := [["m", "n"]]
  expectVerdict r "nl n*m = m*n" [] (Constraint.eq (n * m) (m * n)) (.proved nm)
  expectVerdict r "nl 2*(n*m) = n*m + m*n" [] (Constraint.eq (2 * (n * m)) (n * m + m * n)) (.proved nm)
  expectVerdict r "nl k = n*m |- k = m*n" [Constraint.eq k (n * m)] (Constraint.eq k (m * n)) (.proved nm)
  expectProved r "nl n*m <= n*m + n" [] (Constraint.le (n * m) (n * m + n))
  -- n*m vs n+m: not equal in general; a counterexample is found by evaluation
  let v := entails [] (Constraint.eq (n * m) (n + m))
  check r "nl n*m = n+m not proved" (!v.isProved) s!"got {v}"
  check r "nl n*m = n+m refuted, flagged nonlinear"
    (validRefutation [] (Constraint.eq (n * m) (n + m)) v &&
      (match v with | .refuted _ ps => ps == nm | _ => false)) s!"got {v}"
  -- true statements that need reasoning about the product itself
  expectVerdict r "nl m >= 1 |- n*m >= n is unknown" [Constraint.ge m 1] (Constraint.ge (n * m) n)
    (.unknown (.nonlinear nm))
  expectVerdict r "nl n*n >= n is unknown" [] (Constraint.ge (n * n) n) (.unknown (.nonlinear [["n", "n"]]))
  expectRefuted r "nl n*m >= n refuted" [] (Constraint.ge (n * m) n)
  check r "nl shapes [n*m] vs [m*n]" (shapesEqual [] [n * m] [m * n] == .equal nm)
  check r "nl shapes [n*m] vs [n+m]" (!(shapesEqual [] [n * m] [n + m]).isEqual)

/-! ## Spec examples: slices, shifted indices, shapes -/

def testSpec (r : Counter) : IO Unit := do
  -- `x[1..] - x[..-1]` has type `[n-1] t`
  let a := sliceLength n (some (.fromStart 1)) none
  let b := sliceLength n none (some (.fromEnd 1))
  expectStr r "slice x[1..] length" a.length.toString "n - 1"
  expectStr r "slice x[..-1] length" b.length.toString "n - 1"
  check r "slice x[1..] and x[..-1] same normal form" (a.lengthLin == b.lengthLin)
  check r "slice x[1..] - x[..-1] shapes equal"
    (shapesEqual [Constraint.ge n 1] [a.length] [b.length] == .equal [])
  check r "slice x[1..] obligations" (a.obligations == [Constraint.le 1 n]) s!"{a.obligations}"
  check r "slice x[..-1] obligations" (b.obligations == [Constraint.le 1 n]) s!"{b.obligations}"
  check r "slice x[1..] ok when n >= 1"
    (match checkSlice [Constraint.ge n 1] n (some (.fromStart 1)) none with | .ok _ => true | _ => false)
  check r "slice x[..-1] ok when n >= 1"
    (match checkSlice [Constraint.ge n 1] n none (some (.fromEnd 1)) with | .ok _ => true | _ => false)
  check r "slice x[1..] rejected for unconstrained n (n = 0)"
    (match checkSlice [] n (some (.fromStart 1)) none with
     | .error [(ob, v)] => ob == Constraint.le 1 n && validRefutation [] ob v
     | _ => false)
  -- `x[-3..]` is the last three elements
  let c := sliceLength n (some (.fromEnd 3)) none
  expectStr r "slice x[-3..] length" c.length.toString "3"
  check r "slice x[-3..] obligations" (c.obligations == [Constraint.le 3 n]) s!"{c.obligations}"
  -- `x[lo..hi]` has type `[hi - lo] t`
  let d := sliceLength n (some (.fromStart lo)) (some (.fromStart hi))
  expectStr r "slice x[lo..hi] length" d.length.toString "hi - lo"
  check r "slice x[lo..hi] obligations" (d.obligations == [Constraint.le lo hi, Constraint.le hi n]) s!"{d.obligations}"
  check r "slice x[lo..hi] ok with hyps"
    (match checkSlice [Constraint.le lo hi, Constraint.le hi n] n (some (.fromStart lo)) (some (.fromStart hi)) with
     | .ok _ => true | _ => false)
  check r "slice x[lo..hi] rejected without hyps"
    (match checkSlice [] n (some (.fromStart lo)) (some (.fromStart hi)) with
     | .error fs => fs.length == 2 | _ => false)
  -- whole and constant slices
  check r "slice x[..] is [n]"
    (match checkSlice [] n none none with | .ok s => s.lengthLin == n.lin | _ => false)
  check r "slice x[2..5] of [10] is [3]"
    (match checkSlice [] 10 (some (.fromStart 2)) (some (.fromStart 5)) with
     | .ok s => s.length == SizeExpr.lit 3 | _ => false)
  -- a slice that could run past the end is a compile error
  check r "slice x[0..n+1] past the end"
    (match checkSlice [] n (some (.fromStart 0)) (some (.fromStart (n + 1))) with
     | .error [(ob, v)] => ob == Constraint.le (n + 1) n && v.isRefuted | _ => false)
  check r "slice x[2..5] of [4] past the end"
    (match checkSlice [] 4 (some (.fromStart 2)) (some (.fromStart 5)) with
     | .error [(ob, v)] => ob == Constraint.le 5 4 && v.isRefuted | _ => false)
  check r "slice x[..k] past the end unless k <= n"
    (match checkSlice [] n none (some (.fromStart k)) with
     | .error [(ob, v)] => ob == Constraint.le k n && validRefutation [] ob v | _ => false)
  check r "slice x[..k] ok with k <= n"
    (match checkSlice [Constraint.le k n] n none (some (.fromStart k)) with | .ok _ => true | _ => false)
  check r "slice x[3..2] reversed bounds"
    (match checkSlice [] 10 (some (.fromStart 3)) (some (.fromStart 2)) with
     | .error _ => true | _ => false)
  -- shifted indices
  let rangeIs (res : RangeResult) (l : Nat) (h : String) : Bool :=
    match res with
    | .ok lo hi _ => lo == SizeExpr.lit l && hi.toString == h
    | _ => false
  let stencil := shiftedRange [] [⟨n, [-1, 0, 1]⟩]
  check r "shift 3-point stencil is [1..n-1]" (rangeIs stencil 1 "n - 1")
  check r "shift stencil obligations"
    (match stencil with | .ok _ _ obs => obs == [Constraint.le 1 n, Constraint.le 1 (n - 1)] | _ => false)
  check r "shift y[i] := x[i+1] is [0..n-1]" (rangeIs (shiftedRange [] [⟨n, [1]⟩]) 0 "n - 1")
  check r "shift d[i] := x[i+1] - x[i] is [0..n-1]" (rangeIs (shiftedRange [] [⟨n, [1, 0]⟩]) 0 "n - 1")
  check r "shift x[i] is [0..n]" (rangeIs (shiftedRange [] [⟨n, [0]⟩]) 0 "n")
  check r "shift x[i-1] is [1..n+1]" (rangeIs (shiftedRange [] [⟨n, [-1]⟩]) 1 "n + 1")
  check r "shift x[i-2] + x[i+3] is [2..n-3]" (rangeIs (shiftedRange [] [⟨n, [-2, 3]⟩]) 2 "n - 3")
  check r "shift same array listed twice" (rangeIs (shiftedRange [] [⟨n, [-1]⟩, ⟨n, [1]⟩]) 1 "n - 1")
  check r "shift x:[n] at i, y:[n+1] at i+1" (rangeIs (shiftedRange [] [⟨n, [0]⟩, ⟨n + 1, [1]⟩]) 0 "n")
  check r "shift [4] and [5] intersect" (rangeIs (shiftedRange [] [⟨4, [0]⟩, ⟨5, [0]⟩]) 0 "4")
  check r "shift x:[n], y:[m] ambiguous"
    (match shiftedRange [] [⟨n, [0]⟩, ⟨m, [1]⟩] with | .ambiguous .. => true | _ => false)
  check r "shift x:[n], y:[m], m <= n" (rangeIs (shiftedRange [Constraint.le m n] [⟨n, [0]⟩, ⟨m, [1]⟩]) 0 "m - 1")
  check r "shift x:[n], y:[m], m = n+1" (rangeIs (shiftedRange [Constraint.eq m (n + 1)] [⟨n, [0]⟩, ⟨m, [1]⟩]) 0 "n")
  check r "shift no accesses"
    (match shiftedRange [] [] with | .unconstrained => true | _ => false)
  -- `[0..n-1]` "is `[n-1] t`": Range 0 (n-1) has n-1 elements
  expectProved r "shift size of [1..n-1] is n-2" [Constraint.ge n 2] (Constraint.eq ((n - 1) - 1) (n - 2))
  -- shapes
  check r "shape dot [4] vs [5] refuted"
    (match shapesEqual [] [4] [5] with | .differ 0 v => v.isRefuted | _ => false)
  expectRefuted r "shape dot: n = 4 |- n = 5" [Constraint.eq n 4] (Constraint.eq n 5)
  check r "shape [n,3] = [n,3]" (shapesEqual [] [n, 3] [n, 3] == .equal [])
  check r "shape [n,3] vs [n,4] differs at axis 1"
    (match shapesEqual [] [n, 3] [n, 4] with | .differ 1 v => v.isRefuted | _ => false)
  check r "shape [n] vs [m] refuted"
    (match shapesEqual [] [n] [m] with | .differ 0 v => v.isRefuted | _ => false)
  check r "shape [n] vs [m] with n = m" (shapesEqual [Constraint.eq n m] [n] [m] == .equal [])
  check r "shape rank mismatch" (shapesEqual [] [n] [n, 3] == .rankMismatch 1 2)
  check r "shape [m-1,3] = [n,3] with m = n+1"
    (shapesEqual [Constraint.eq m (n + 1)] [m - 1, 3] [n, 3] == .equal [])
  check r "shape [n+1+n] = [2*n+1]" (shapesEqual [] [n + 1 + n] [2 * n + 1] == .equal [])

/-! ## Soundness sweep against brute force -/

/-- Truncating evaluation (ℕ subtraction floors at 0): the reading most
hostile to the solver's integer treatment of hypotheses. -/
def evalTrunc (σ : Assignment) : SizeExpr → Nat
  | .var v => (List.lookup v σ).getD 0
  | .lit c => c
  | .add a b => evalTrunc σ a + evalTrunc σ b
  | .sub a b => evalTrunc σ a - evalTrunc σ b
  | .mul a b => evalTrunc σ a * evalTrunc σ b

def holdsTrunc (σ : Assignment) (c : C) : Bool :=
  let a := evalTrunc σ c.lhs
  let b := evalTrunc σ c.rhs
  match c.rel with
  | .eq => a == b | .le => a ≤ b | .lt => a < b | .ge => a ≥ b | .gt => a > b

def grid : List Assignment := Id.run do
  let mut out := []
  for a in List.range 7 do
    for b in List.range 7 do
      for c in List.range 7 do
        out := [("x", a), ("y", b), ("z", c)] :: out
  return out

def pool : List C :=
  [ Constraint.le x y, Constraint.lt x y, Constraint.eq x y, Constraint.eq (x + 1) y, Constraint.le (2 * x) 3,
    Constraint.eq (2 * x) (2 * y + 1), Constraint.le (x + y) z, Constraint.le z 4, Constraint.ge x 2,
    Constraint.le (y - x) 2, Constraint.eq (x - 1) y, Constraint.eq (2 * x + 3 * y) 6, Constraint.ge (3 * x) 4,
    Constraint.eq (x * y) z, Constraint.eq z (x - y), Constraint.eq (x + y) z, Constraint.eq (2 * z) (x + y),
    Constraint.ge (x * y) x, Constraint.gt (3 * z) (2 * y + 1), Constraint.eq (x - y) 0, Constraint.le (2 * y) (3 * x + 1),
    Constraint.eq (x * y) (y * x) ]

structure SweepStats where
  proved : Nat := 0
  refuted : Nat := 0
  unknown : Nat := 0
  /-- unknown although brute force found no counterexample in the grid -/
  unknownNoCex : Nat := 0

/-- Check one system. Returns an error description if the verdict is wrong. -/
def sweepOne (hyps : List C) (goal : C) (st : SweepStats) : SweepStats × Option String :=
  -- goal "holds" at σ only if it is defined and true
  let bruteCex := grid.find? fun σ =>
    hyps.all (holdsTrunc σ) && goal.eval σ != some true
  match entails hyps goal with
  | .proved _ =>
    ({ st with proved := st.proved + 1 },
      bruteCex.map fun σ => s!"UNSOUND proved, but fails at {σ}")
  | v@(.refuted σ _) =>
    ({ st with refuted := st.refuted + 1 },
      if validRefutation hyps goal v then none else some s!"bad counterexample {σ}")
  | .unknown _ =>
    ({ st with unknown := st.unknown + 1
               unknownNoCex := st.unknownNoCex + (if bruteCex.isNone then 1 else 0) }, none)

def testSweep (r : Counter) : IO Unit := do
  let mut st : SweepStats := {}
  let mut systems : List (List C) := [[]]
  for h in pool do
    systems := [h] :: systems
  for h1 in pool do
    for h2 in pool do
      systems := [h1, h2] :: systems
  let triples : List (List C) :=
    [ [Constraint.le x y, Constraint.le y z, Constraint.le z 4], [Constraint.eq (x + 1) y, Constraint.eq (y + 1) z, Constraint.ge x 2],
      [Constraint.le (2 * x) 3, Constraint.eq (x + y) z, Constraint.le z 4], [Constraint.eq (x - 1) y, Constraint.ge x 2, Constraint.le (x + y) z],
      [Constraint.eq (x * y) z, Constraint.le z 4, Constraint.ge x 2], [Constraint.eq z (x - y), Constraint.le y x, Constraint.le x 3] ]
  systems := triples ++ systems
  let mut count := 0
  for hyps in systems do
    for goal in pool do
      count := count + 1
      let (st', err) := sweepOne hyps goal st
      st := st'
      match err with
      | some e =>
        let hs := ", ".intercalate (hyps.map toString)
        check r "sweep" false s!"[{hs}] |- {goal}: {e}"
      | none => check r "sweep" true
  IO.println s!"sweep: {count} systems over x,y,z in 0..6: {st.proved} proved, {st.refuted} refuted, {st.unknown} unknown ({st.unknownNoCex} of them with no counterexample in the grid)"

end ShapeTest

def main : IO UInt32 := do
  let r ← IO.mkRef ((0, 0) : Nat × Nat)
  ShapeTest.testNormalization r
  ShapeTest.testEntailment r
  ShapeTest.testSubtraction r
  ShapeTest.testNonlinear r
  ShapeTest.testSpec r
  ShapeTest.testSweep r
  let (p, f) ← r.get
  IO.println s!"shape-test: {p} passed, {f} failed"
  return if f == 0 then 0 else 1
