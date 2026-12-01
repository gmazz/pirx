/-
Helpers for the type checker: slices, shifted-index ranges, shape equality
(spec section 5, "Shifted indices" and "Slices").
-/
import Pirx.Shape.Entail

namespace Pirx.Shape

/-! ### Slices -/

/-- One bound of a slice `x[lo..hi]`. `fromEnd k` is the spec's negative
bound `-k`, i.e. position `n - k`. -/
inductive SliceBound where
  | fromStart (e : SizeExpr)
  | fromEnd (e : SizeExpr)
  deriving Repr, BEq, Inhabited

def SliceBound.resolve (n : SizeExpr) : SliceBound → SizeExpr
  | .fromStart e => e
  | .fromEnd e => .sub n e

/-- A slice of an array of size `n`, before checking. -/
structure Slice where
  /-- Absolute bounds (omitted `lo` is 0, omitted `hi` is `n`, `-k` is `n - k`). -/
  lo : SizeExpr
  hi : SizeExpr
  /-- Normal form of `hi - lo`. -/
  lengthLin : Lin
  /-- `lengthLin` as a canonical size expression: the `s` in the result type `[s] t`. -/
  length : SizeExpr
  /-- What must be entailed for the slice to be legal: `lo <= hi`, `hi <= n`
  and the side conditions of any subtraction (`k <= n` for a bound `-k`).
  Obligations that hold for all sizes, or follow from earlier ones, are omitted. -/
  obligations : List Constraint
  deriving Repr, Inhabited

/-- Result size and obligations of `x[lo..hi]` for `x : [n] t`. -/
def sliceLength (n : SizeExpr) (lo hi : Option SliceBound) : Slice :=
  let l := match lo with
    | some b => b.resolve n
    | none => .lit 0
  let h := match hi with
    | some b => b.resolve n
    | none => n
  let len := (SizeExpr.sub h l).lin
  { lo := l, hi := h, lengthLin := len, length := len.toExpr
    obligations := pruneObligations
      (n.sides ++ l.sides ++ h.sides ++ [Constraint.le l h, Constraint.le h n]) }

/-- Check a slice under hypotheses: the slice if every obligation is proved,
otherwise the failing obligations with their verdicts (a `refuted` verdict
carries sizes for which the slice runs out of bounds). -/
def checkSlice (hyps : List Constraint) (n : SizeExpr) (lo hi : Option SliceBound) :
    Except (List (Constraint × Verdict)) Slice :=
  let s := sliceLength n lo hi
  match checkObligations hyps s.obligations with
  | [] => .ok s
  | fails => .error fails

/-! ### Shifted indices -/

/-- All uses of one index variable on one array axis of size `size`:
`x[i-1] + x[i] + x[i+1]` over `x : [n]` is `⟨n, [-1, 0, 1]⟩`. -/
structure Access where
  size : SizeExpr
  shifts : List Int
  deriving Repr, Inhabited

inductive RangeResult where
  /-- The index set is `Range lo hi`. `obligations` (`lo <= hi` plus
  subtraction side conditions) must hold for the range to be well formed. -/
  | ok (lo hi : SizeExpr) (obligations : List Constraint)
  /-- Several arrays bound the index from above and the hypotheses do not
  determine which candidate upper bound is smallest. -/
  | ambiguous (lo : SizeExpr) (candidates : List SizeExpr)
  /-- No access constrains the index. -/
  | unconstrained
  deriving Repr, Inhabited

/-- Index set of an element definition whose right side uses the index with
the given constant shifts: the positions `i >= 0` with `0 <= i + s < size`
for every access. The lower bound is the literal `max 0 (-s)` over all
shifts; the upper bound is the minimum over arrays of `size - max shift`,
chosen using `hyps` when the arrays differ. -/
def shiftedRange (hyps : List Constraint) (accesses : List Access) : RangeResult :=
  let used := accesses.filter (!·.shifts.isEmpty)
  if used.isEmpty then .unconstrained else
  let allShifts := used.flatMap (·.shifts)
  let lo : SizeExpr := .lit (allShifts.foldl (fun m s => max m (-s)) 0).toNat
  let cands : List Lin := (used.map fun a =>
    match a.shifts with
    | [] => a.size.lin
    | s :: ss => a.size.lin.add (.ofConst (-(ss.foldl max s)))).eraseDups
  let hs := (prepareHyps hyps).1
  match cands.find? fun c => cands.all fun d => coreProves hs ⟨d.sub c, false⟩ with
  | some c =>
    let hi := c.toExpr
    .ok lo hi (pruneObligations
      (used.flatMap (·.size.sides) ++ hi.sides ++ [Constraint.le lo hi]))
  | none => .ambiguous lo (cands.map (·.toExpr))

/-! ### Shapes -/

inductive ShapeVerdict where
  /-- Same rank and every axis proved equal. `products`: products of variables involved. -/
  | equal (products : List Atom)
  | rankMismatch (left right : Nat)
  /-- First axis (0-based) not proved equal, with the verdict for it. -/
  | differ (axis : Nat) (verdict : Verdict)
  deriving Repr, BEq, Inhabited

def ShapeVerdict.isEqual : ShapeVerdict → Bool
  | .equal _ => true
  | _ => false

private def shapesAux (hyps : List Constraint) :
    Nat → List Atom → List SizeExpr → List SizeExpr → ShapeVerdict
  | _, acc, [], _ => .equal acc
  | _, acc, _, [] => .equal acc
  | i, acc, a :: as, b :: bs =>
    match entails hyps (.eq a b) with
    | .proved o => shapesAux hyps (i + 1) (acc ++ o).eraseDups as bs
    | v => .differ i v

/-- Are two shapes (lists of sizes, axis by axis) equal under `hyps`? -/
def shapesEqual (hyps : List Constraint) (s1 s2 : List SizeExpr) : ShapeVerdict :=
  if s1.length != s2.length then .rankMismatch s1.length s2.length
  else shapesAux hyps 0 [] s1 s2

end Pirx.Shape
