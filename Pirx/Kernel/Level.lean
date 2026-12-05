/-
Universe levels (docs/kernel.md section 1) and their comparison.

`u ≤ v` is decided for every value of the parameters: `imax` is first pushed
down until each remaining `imax` has a parameter as its second argument; a case
split on such a parameter `p` (`p = 0` or `p = q + 1`) removes it; with no
`imax` left both sides are maxima of `param + k` and `k`, which compare
exactly. Part of the trusted kernel: depends on nothing else in `Pirx/`.
-/
namespace Pirx.Kernel

abbrev Name := String

/-- Cached facts about a level, computed once per node. -/
structure LevelData where
  hash : UInt64
  depth : Nat
  hasParam : Bool
  deriving Inhabited

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (name : Name)
with
  @[computed_field] data : Level → LevelData
    | .zero => ⟨2221, 1, false⟩
    | .succ l => ⟨mixHash 2243 l.data.hash, l.data.depth + 1, l.data.hasParam⟩
    | .max a b => ⟨mixHash 2251 (mixHash a.data.hash b.data.hash),
        Nat.max a.data.depth b.data.depth + 1, a.data.hasParam || b.data.hasParam⟩
    | .imax a b => ⟨mixHash 2267 (mixHash a.data.hash b.data.hash),
        Nat.max a.data.depth b.data.depth + 1, a.data.hasParam || b.data.hasParam⟩
    | .param n => ⟨mixHash 2269 (hash n), 1, true⟩
  deriving Inhabited

namespace Level

def hash (l : Level) : UInt64 := l.data.hash
def depth (l : Level) : Nat := l.data.depth
def hasParam (l : Level) : Bool := l.data.hasParam

/-- Structural equality. -/
def eqv : Level → Level → Bool
  | zero, zero => true
  | succ a, succ b => a.eqv b
  | max a b, max c d => a.hash == c.hash && b.hash == d.hash && a.eqv c && b.eqv d
  | imax a b, imax c d => a.hash == c.hash && b.hash == d.hash && a.eqv c && b.eqv d
  | param a, param b => a == b
  | _, _ => false

instance : BEq Level := ⟨eqv⟩
instance : Hashable Level := ⟨hash⟩

def ofNat : Nat → Level
  | 0 => zero
  | n + 1 => succ (ofNat n)

def isZero : Level → Bool
  | zero => true
  | _ => false

/-- The value of a level without parameters. -/
def toNat? : Level → Option Nat
  | zero => some 0
  | succ l => (· + 1) <$> l.toNat?
  | max a b => do return Nat.max (← a.toNat?) (← b.toNat?)
  | imax a b => do
    let y ← b.toNat?
    if y == 0 then return 0 else return Nat.max (← a.toNat?) y
  | param _ => none

/-- Every parameter name occurring in the level (with repetitions). -/
def params : Level → List Name
  | zero => []
  | succ l => l.params
  | max a b | imax a b => a.params ++ b.params
  | param n => [n]

/-- Replace parameter `ps[i]` by `ls[i]`; parameters not listed stay. -/
def instantiate (ps : List Name) (ls : List Level) (l : Level) : Level :=
  if !l.hasParam then l else go l
where
  go : Level → Level
    | zero => zero
    | succ l => succ (instantiate ps ls l)
    | max a b => max (instantiate ps ls a) (instantiate ps ls b)
    | imax a b => imax (instantiate ps ls a) (instantiate ps ls b)
    | param n =>
      match (ps.zip ls).find? (·.1 == n) with
      | some (_, v) => v
      | none => param n

/-! ### Elimination of `imax` -/

/-- A sufficient test that a level is not `0` for any value of the
parameters: a successor, a maximum with such a side, or an `imax` whose
second argument is such a level. -/
def neverZero : Level → Bool
  | zero | param _ => false
  | succ _ => true
  | max a b => neverZero a || neverZero b
  | imax _ b => neverZero b

/-- `imax a b` with `b` already in pushed-down form. When `b` is never `0`
this is `max a b`; without that case a chain `imax a1 (imax a2 ...)` of
closed levels would double at every step. -/
def mkIMaxCore (a : Level) (b : Level) : Level :=
  if neverZero b then max a b else go b
where
  go : Level → Level
    | zero => zero
    | succ b => max a (succ b)
    | max b c => max (go b) (go c)
    | imax b c => max (go c) (imax b c)
    | param p => imax a (param p)

/-- Push every `imax` down until its second argument is a parameter. The
result means the same level for every value of the parameters. -/
def pushIMax : Level → Level
  | zero => zero
  | succ l => succ (pushIMax l)
  | max a b => max (pushIMax a) (pushIMax b)
  | imax a b => mkIMaxCore (pushIMax a) (pushIMax b)
  | param p => param p

/-- A parameter that is the second argument of a remaining `imax`. -/
def stuckParam? : Level → Option Name
  | zero | param _ => none
  | succ l => stuckParam? l
  | max a b => stuckParam? a <|> stuckParam? b
  | imax a b =>
    match b with
    | param p => some p
    | _ => stuckParam? a <|> stuckParam? b

/-- Distinct stuck parameters, an upper bound on the case splits needed. -/
def stuckParams (l : Level) : List Name :=
  go l []
where
  go : Level → List Name → List Name
    | zero, acc | param _, acc => acc
    | succ l, acc => go l acc
    | max a b, acc => go b (go a acc)
    | imax a b, acc =>
      let acc := go b (go a acc)
      match b with
      | param p => if acc.contains p then acc else p :: acc
      | _ => acc

/-- One term of a maximum: `param + k` (`some p`) or the constant `k`. -/
abbrev MaxItem := Option Name × Nat

/-- Flatten an `imax`-free level into the maximum of its items. -/
def toMaxItems : Level → Nat → List MaxItem → List MaxItem
  | zero, k, acc => (none, k) :: acc
  | succ l, k, acc => toMaxItems l (k + 1) acc
  | max a b, k, acc => toMaxItems a k (toMaxItems b k acc)
  | imax a b, k, acc => toMaxItems a k (toMaxItems b k acc) -- not reached after splitting
  | param p, k, acc => (some p, k) :: acc

/-- `max lhs ≤ max rhs` for every value of the parameters. A constant `k`
needs some right item with offset at least `k` (its value at all parameters
zero is its offset); `p + k` needs a right item `p + k'` with `k ≤ k'`. -/
def itemsLe (lhs rhs : List MaxItem) : Bool :=
  lhs.all fun
    | (none, k) => rhs.any (fun (_, k') => k ≤ k')
    | (some p, k) => rhs.any (fun (q, k') => q == some p && k ≤ k')

/-- Decide `a ≤ b` by case splits on stuck parameters (`fuel` bounds their
number; each split removes one parameter for good). -/
def leqSplit : Nat → Level → Level → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    let a := pushIMax a
    let b := pushIMax b
    match stuckParam? a <|> stuckParam? b with
    | none => itemsLe (toMaxItems a 0 []) (toMaxItems b 0 [])
    | some p =>
      let z := [zero]
      let s := [succ (param p)]
      leqSplit fuel (instantiate [p] z a) (instantiate [p] z b) &&
      leqSplit fuel (instantiate [p] s a) (instantiate [p] s b)

/-- More case splits than this are refused rather than tried (2^n cases). -/
def maxSplitParams : Nat := 12

/-- Number of distinct parameters a comparison of `a` and `b` may split on. -/
def splitCount (a b : Level) : Nat :=
  ((stuckParams (pushIMax a)) ++ (stuckParams (pushIMax b))).eraseDups.length

/-- Tree size of a level. -/
def size : Level → Nat
  | zero | param _ => 1
  | succ l => l.size + 1
  | max a b | imax a b => a.size + b.size + 1

/-- An upper bound on the work of `equiv? a b`, for the checker's budget. -/
def compareCost (a b : Level) : Nat :=
  if a.eqv b then 1 else (2 ^ Nat.min (splitCount a b) (maxSplitParams + 1)) * (a.size + b.size)

/-- `a ≤ b` for every value of the parameters; `none` when the comparison
needs more than `maxSplits` case splits. -/
def leq? (a b : Level) (maxSplits : Nat := maxSplitParams) : Option Bool :=
  if a.eqv b then some true
  else
    let n := splitCount a b
    if n > maxSplits then none
    else some (leqSplit (n + 1) a b)

/-- `a = b` for every value of the parameters. -/
def equiv? (a b : Level) (maxSplits : Nat := maxSplitParams) : Option Bool :=
  if a.eqv b then some true
  else do
    if !(← leq? a b maxSplits) then return false
    leq? b a maxSplits

/-! ### Simplification, used only for printing -/

/-- Simplification compares levels only when they are this small, so printing
stays cheap on any level. -/
def simpCompareLimit : Nat := 32

/-- `≤` for simplification: `false` when unknown or too costly. -/
def leqCheap (a b : Level) : Bool :=
  a.depth + b.depth ≤ simpCompareLimit && leq? a b 3 == some true

def isNeverZero (l : Level) : Bool :=
  leqCheap (succ zero) l

/-- A simpler level equal to `l` for every value of the parameters. -/
def simp : Level → Level
  | zero => zero
  | param p => param p
  | succ l => succ (simp l)
  | max a b => mkMax (simp a) (simp b)
  | imax a b =>
    let a := simp a
    let b := simp b
    if b.toNat? == some 0 then zero
    else if isNeverZero b then mkMax a b
    else if a.toNat? == some 0 then b
    else if a.eqv b then a
    else imax a b
where
  mkMax (a b : Level) : Level :=
    match a.toNat?, b.toNat? with
    | some x, some y => ofNat (Nat.max x y)
    | _, _ =>
      if a.eqv b then a
      else if a.toNat? == some 0 then b
      else if b.toNat? == some 0 then a
      else if leqCheap a b then b
      else if leqCheap b a then a
      else max a b

end Level
end Pirx.Kernel
