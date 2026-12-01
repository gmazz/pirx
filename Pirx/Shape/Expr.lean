/-
Size expressions and constraints over them (spec section 4, rules 3 and 4).
Sizes are natural numbers; every variable ranges over ℕ.
-/
namespace Pirx.Shape

/-- A size expression: variables, natural literals, `+`, `-`, `*`.
`sub a b` is natural-number subtraction and is only meaningful when `b <= a`. -/
inductive SizeExpr where
  | var (name : String)
  | lit (n : Nat)
  | add (a b : SizeExpr)
  | sub (a b : SizeExpr)
  | mul (a b : SizeExpr)
  deriving Repr, BEq, Inhabited

/-- A valuation of size variables. Variables not listed are read as 0. -/
abbrev Assignment := List (String × Nat)

namespace SizeExpr

instance : OfNat SizeExpr n := ⟨.lit n⟩
instance : Add SizeExpr := ⟨.add⟩
instance : Sub SizeExpr := ⟨.sub⟩
instance : Mul SizeExpr := ⟨.mul⟩

private def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- Print with minimal parentheses. `p` is the binding strength required by the context. -/
def toStringPrec : SizeExpr → Nat → String
  | .var x, _ => x
  | .lit n, _ => toString n
  | .add a b, p => paren (p > 0) (toStringPrec a 0 ++ " + " ++ toStringPrec b 1)
  | .sub a b, p => paren (p > 0) (toStringPrec a 0 ++ " - " ++ toStringPrec b 1)
  | .mul a b, p => paren (p > 1) (toStringPrec a 1 ++ " * " ++ toStringPrec b 2)

protected def toString (e : SizeExpr) : String := toStringPrec e 0

instance : ToString SizeExpr := ⟨SizeExpr.toString⟩

/-- Variables occurring in the expression, without duplicates. -/
def vars : SizeExpr → List String
  | .var x => [x]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b => (vars a ++ vars b).eraseDups

/-- Evaluate over ℕ. `none` when some subtraction `a - b` has `b > a`. -/
def eval (σ : Assignment) : SizeExpr → Option Nat
  | .var x => some ((List.lookup x σ).getD 0)
  | .lit n => some n
  | .add a b => do let x ← eval σ a; let y ← eval σ b; pure (x + y)
  | .mul a b => do let x ← eval σ a; let y ← eval σ b; pure (x * y)
  | .sub a b => do
    let x ← eval σ a
    let y ← eval σ b
    if y ≤ x then pure (x - y) else none

end SizeExpr

/-- Comparison relations. `lt`, `ge`, `gt` are sugar over `le`. -/
inductive Rel where
  | eq | le | lt | ge | gt
  deriving Repr, BEq, Inhabited

/-- A constraint `lhs rel rhs` between two size expressions. -/
structure Constraint where
  lhs : SizeExpr
  rel : Rel
  rhs : SizeExpr
  deriving Repr, BEq, Inhabited

namespace Constraint

def eq (a b : SizeExpr) : Constraint := ⟨a, .eq, b⟩
def le (a b : SizeExpr) : Constraint := ⟨a, .le, b⟩
def lt (a b : SizeExpr) : Constraint := ⟨a, .lt, b⟩
def ge (a b : SizeExpr) : Constraint := ⟨a, .ge, b⟩
def gt (a b : SizeExpr) : Constraint := ⟨a, .gt, b⟩

protected def toString (c : Constraint) : String :=
  let op := match c.rel with
    | .eq => " = " | .le => " <= " | .lt => " < " | .ge => " >= " | .gt => " > "
  c.lhs.toString ++ op ++ c.rhs.toString

instance : ToString Constraint := ⟨Constraint.toString⟩

def vars (c : Constraint) : List String := (c.lhs.vars ++ c.rhs.vars).eraseDups

/-- Truth value under `σ`; `none` when a subtraction in it underflows. -/
def eval (σ : Assignment) (c : Constraint) : Option Bool := do
  let a ← c.lhs.eval σ
  let b ← c.rhs.eval σ
  pure <| match c.rel with
    | .eq => a == b
    | .le => a ≤ b
    | .lt => a < b
    | .ge => a ≥ b
    | .gt => a > b

end Constraint

end Pirx.Shape
