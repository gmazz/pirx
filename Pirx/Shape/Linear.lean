/-
Normal form for size expressions: an integer polynomial kept as a constant
plus a sorted list of (atom, coefficient) pairs. An atom is a sorted product
of variables; atoms of degree 1 are ordinary variables, atoms of degree >= 2
are the "nonlinear" products of rule 4 and are treated as opaque unknowns.
-/
import Pirx.Shape.Expr

namespace Pirx.Shape

/-- A product of variables, sorted, so `n*m` and `m*n` are the same atom.
Degree 1 is a plain variable; degree >= 2 is an opaque nonlinear atom. -/
abbrev Atom := List String

def atomCmp : Atom → Atom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => atomCmp as bs
    | o => o

private def insertStr (s : String) : List String → List String
  | [] => [s]
  | t :: ts => if compare s t != .gt then s :: t :: ts else t :: insertStr s ts

/-- Product of two atoms (sorted merge). -/
def atomMul (a b : Atom) : Atom := a.foldl (fun acc s => insertStr s acc) b

def atomToString (a : Atom) : String := "*".intercalate a

/-- Add `c * a` into a sorted term list, keeping it sorted and free of zeros. -/
def insertTerm (a : Atom) (c : Int) : List (Atom × Int) → List (Atom × Int)
  | [] => if c == 0 then [] else [(a, c)]
  | (b, d) :: rest =>
    match atomCmp a b with
    | .lt => if c == 0 then (b, d) :: rest else (a, c) :: (b, d) :: rest
    | .eq => if c + d == 0 then rest else (b, c + d) :: rest
    | .gt => (b, d) :: insertTerm a c rest

/-- Canonical linear form `const + Σ coeff * atom`. Invariant: `terms` is
strictly sorted by `atomCmp`, atoms are nonempty and sorted, coefficients are
nonzero. Two expressions denote the same polynomial iff their forms are `==`. -/
structure Lin where
  const : Int := 0
  terms : List (Atom × Int) := []
  deriving BEq, Repr, Inhabited

namespace Lin

def zero : Lin := {}
def ofConst (c : Int) : Lin := { const := c }
def ofVar (x : String) : Lin := { terms := [([x], 1)] }

def addMono (p : Lin) (a : Atom) (c : Int) : Lin :=
  if a.isEmpty then { p with const := p.const + c }
  else { p with terms := insertTerm a c p.terms }

def add (p q : Lin) : Lin :=
  { const := p.const + q.const
    terms := q.terms.foldl (fun acc (a, c) => insertTerm a c acc) p.terms }

def scale (k : Int) (p : Lin) : Lin :=
  if k == 0 then zero
  else { const := k * p.const, terms := p.terms.map fun (a, c) => (a, k * c) }

def neg (p : Lin) : Lin := scale (-1) p
def sub (p q : Lin) : Lin := add p (neg q)

private def monos (p : Lin) : List (Atom × Int) := ([], p.const) :: p.terms

/-- Polynomial product. Linear iff one side is constant; otherwise the result
contains atoms of degree >= 2. -/
def mul (p q : Lin) : Lin :=
  p.monos.foldl (fun acc (a, c) =>
    q.monos.foldl (fun acc (b, d) => acc.addMono (atomMul a b) (c * d)) acc) zero

def coeff (p : Lin) (a : Atom) : Int := (List.lookup a p.terms).getD 0
def atoms (p : Lin) : List Atom := p.terms.map (·.1)
/-- Atoms of degree >= 2 (products of variables). -/
def opaqueAtoms (p : Lin) : List Atom := p.atoms.filter (·.length ≥ 2)
/-- True when no product of variables occurs (rule 3); false means rule 4 applies. -/
def isLinear (p : Lin) : Bool := p.opaqueAtoms.isEmpty
def isConst (p : Lin) : Bool := p.terms.isEmpty

def remove (p : Lin) (a : Atom) : Lin :=
  { p with terms := p.terms.filter fun (b, _) => b != a }

/-- Replace atom `x` (as an unknown) by `e`. -/
def subst (p : Lin) (x : Atom) (e : Lin) : Lin :=
  let c := p.coeff x
  if c == 0 then p else (p.remove x).add (e.scale c)

/-- Value with atoms read from `val` (missing atoms are 0). -/
def eval (val : List (Atom × Int)) (p : Lin) : Int :=
  p.terms.foldl (fun s (a, c) => s + c * (List.lookup a val).getD 0) p.const

protected def toString (p : Lin) : String :=
  let ts : List (Bool × String) := p.terms.map fun (a, c) =>
    (decide (c < 0), (if c.natAbs == 1 then "" else toString c.natAbs ++ "*") ++ atomToString a)
  let parts := ts ++
    (if p.const != 0 || p.terms.isEmpty then [(decide (p.const < 0), toString p.const.natAbs)] else [])
  match parts with
  | [] => "0"
  | (n, s) :: rest =>
    rest.foldl (fun acc (n, s) => acc ++ (if n then " - " else " + ") ++ s)
      (if n then "-" ++ s else s)

instance : ToString Lin := ⟨Lin.toString⟩

private def atomExpr : Atom → SizeExpr
  | [] => .lit 1
  | x :: xs => xs.foldl (fun e y => .mul e (.var y)) (.var x)

private def sumExprs : List SizeExpr → Option SizeExpr
  | [] => none
  | e :: es => some (es.foldl .add e)

/-- Back to a `SizeExpr` in canonical shape: positive part minus negative
part, e.g. `2 * n + 1`, `n - 1`. A form with only negative parts becomes
`0 - e`, which is not a valid size for any assignment where `e > 0`. -/
def toExpr (p : Lin) : SizeExpr :=
  let term (a : Atom) (c : Nat) : SizeExpr :=
    if c == 1 then atomExpr a else .mul (.lit c) (atomExpr a)
  let pos := (p.terms.filter (·.2 > 0)).map (fun (a, c) => term a c.natAbs) ++
    (if p.const > 0 then [SizeExpr.lit p.const.natAbs] else [])
  let neg := (p.terms.filter (·.2 < 0)).map (fun (a, c) => term a c.natAbs) ++
    (if p.const < 0 then [SizeExpr.lit p.const.natAbs] else [])
  match sumExprs pos, sumExprs neg with
  | none, none => .lit 0
  | some a, none => a
  | some a, some b => .sub a b
  | none, some b => .sub (.lit 0) b

end Lin

/-- Linearize a size expression. Returns the normal form, computed with
integer subtraction, together with the side conditions `b <= a` (one per
`a - b` occurring in the expression) under which that integer reading agrees
with natural-number subtraction. The caller must discharge them. -/
def linearize : SizeExpr → Lin × List Constraint
  | .var x => (Lin.ofVar x, [])
  | .lit n => (Lin.ofConst n, [])
  | .add a b =>
    let (la, sa) := linearize a
    let (lb, sb) := linearize b
    (la.add lb, sa ++ sb)
  | .mul a b =>
    let (la, sa) := linearize a
    let (lb, sb) := linearize b
    (la.mul lb, sa ++ sb)
  | .sub a b =>
    let (la, sa) := linearize a
    let (lb, sb) := linearize b
    (la.sub lb, sa ++ sb ++ [Constraint.le b a])

/-- Normal form only (side conditions dropped; see `linearize`). -/
def SizeExpr.lin (e : SizeExpr) : Lin := (linearize e).1

/-- Subtraction side conditions of an expression. -/
def SizeExpr.sides (e : SizeExpr) : List Constraint := (linearize e).2

/-- Canonical `SizeExpr` for `e` (valid under `e.sides`). -/
def SizeExpr.normalize (e : SizeExpr) : SizeExpr := e.lin.toExpr

/-- Products of variables occurring in `e` after normalization of each
subexpression (rule 4). Empty iff `e` is linear. -/
def SizeExpr.opaqueAtoms : SizeExpr → List Atom
  | .var _ | .lit _ => []
  | e@(.add a b) | e@(.sub a b) | e@(.mul a b) =>
    (e.lin.opaqueAtoms ++ opaqueAtoms a ++ opaqueAtoms b).eraseDups

end Pirx.Shape
