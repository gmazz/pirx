/-
Interpreter: floats (docs/run.md, "Numbers at run time" and "Floats").

Decimal literals are rounded to the nearest binary64 or binary32 value (ties
to even) with exact arithmetic on `Nat`, and values are printed as the
shortest decimal that reads back as the same value, also found with exact
arithmetic. Nothing here uses the host's own decimal conversions.
-/

namespace Pirx.Run

/-- An IEEE binary format: `p` significand bits (with the hidden bit),
`emin` the exponent of the smallest subnormal's unit, `emax` the largest `e`
with `q * 2^e` finite for `q < 2^p`. -/
structure FFormat where
  p : Nat
  /-- The exponent of one unit in the last place of subnormals. -/
  eminUlp : Int
  /-- The largest exponent of the unit in the last place. -/
  emaxUlp : Int
  /-- Exponent bias of the encoding. -/
  bias : Nat
  /-- Width of the exponent field. -/
  ebits : Nat

def fmt64 : FFormat := { p := 53, eminUlp := -1074, emaxUlp := 971, bias := 1023, ebits := 11 }
def fmt32 : FFormat := { p := 24, eminUlp := -149, emaxUlp := 104, bias := 127, ebits := 8 }

/-- Number of decimal digits of a positive number (1 for 0). -/
def numDigits (n : Nat) : Nat := (toString n).length

/-- `n * 2^e` for an integer `e`, as a fraction `num / den`. -/
def scale2 (n : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (n * 2 ^ e.toNat, 1) else (n, 2 ^ e.natAbs)

/-- `n * 10^e` as a fraction. -/
def scale10 (n : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (n * 10 ^ e.toNat, 1) else (n, 10 ^ e.natAbs)

/-- The bits of the value nearest to `num / den` (positive), ties to even,
with the sign bit clear; infinity when the value is too large. -/
def roundToBits (f : FFormat) (num den : Nat) : Nat := Id.run do
  if num == 0 then return 0
  -- e such that 2^(p-1) <= num / (den * 2^e) < 2^p, clamped below for subnormals
  let ln : Int := num.log2
  let ld : Int := den.log2
  let mut e : Int := ln - ld - (f.p - 1 : Nat)
  -- adjust the estimate so that q is in [2^(p-1), 2^p)
  for _ in [0:4] do
    let (a, b) := if e ≥ 0 then (num, den * 2 ^ e.toNat) else (num * 2 ^ e.natAbs, den)
    let q := a / b
    if q < 2 ^ (f.p - 1) then e := e - 1
    else if q ≥ 2 ^ f.p then e := e + 1
    else break
  if e < f.eminUlp then e := f.eminUlp
  let (a, b) := if e ≥ 0 then (num, den * 2 ^ e.toNat) else (num * 2 ^ e.natAbs, den)
  let mut q := a / b
  let r := a % b
  if 2 * r > b || (2 * r == b && q % 2 == 1) then q := q + 1
  if q == 2 ^ f.p then
    q := q / 2
    e := e + 1
  let infBits := (2 ^ f.ebits - 1) * 2 ^ (f.p - 1)
  if e > f.emaxUlp then return infBits
  if q < 2 ^ (f.p - 1) then return q  -- subnormal (biased exponent 0)
  let biased := (e - f.eminUlp).toNat + 1
  return biased * 2 ^ (f.p - 1) + (q - 2 ^ (f.p - 1))

/-- A decoded float: `none` for infinities and NaN. Finite values are
`(-1)^neg * q * 2^e`. -/
structure Decoded where
  neg : Bool
  q : Nat
  e : Int

inductive FClass where
  | finite (d : Decoded)
  | inf (neg : Bool)
  | nan

def decodeBits (f : FFormat) (bits : Nat) : FClass :=
  let width := f.ebits + f.p
  let neg := bits / 2 ^ (width - 1) % 2 == 1
  let biased := bits / 2 ^ (f.p - 1) % 2 ^ f.ebits
  let frac := bits % 2 ^ (f.p - 1)
  if biased == 2 ^ f.ebits - 1 then
    if frac == 0 then .inf neg else .nan
  else if biased == 0 then .finite { neg, q := frac, e := f.eminUlp }
  else .finite { neg, q := frac + 2 ^ (f.p - 1), e := f.eminUlp + (biased - 1 : Nat) }

/-- The bits of the decimal `(-1)^neg * mant * 10^exp`. -/
def decimalToBits (f : FFormat) (neg : Bool) (mant : Nat) (exp : Int) : Nat :=
  let (n, d) := scale10 mant exp
  let b := roundToBits f n d
  if neg then b + 2 ^ (f.ebits + f.p - 1) else b

/-- Compare `a/b` with `c/d`. -/
def cmpFrac (a b c d : Nat) : Ordering := compare (a * d) (c * b)

/-- The shortest digits `(c, s)` with `c * 10^s` reading back as the finite,
nonzero value `q * 2^e`; among the shortest, the nearest, then the one with
an even last digit. `c` has no trailing zero. -/
def shortestDigits (f : FFormat) (q : Nat) (e : Int) : Nat × Int := Id.run do
  let (vn, vd) := scale2 q e
  let target := roundToBits f vn vd
  -- E10 = floor(log10 v)
  let mut e10 : Int := (numDigits vn : Int) - (numDigits vd : Int)
  for _ in [0:4] do
    let (pn, pd) := scale10 1 e10
    -- v >= 10^e10 ?
    if cmpFrac vn vd pn pd == .lt then e10 := e10 - 1
    else
      let (pn2, pd2) := scale10 1 (e10 + 1)
      if cmpFrac vn vd pn2 pd2 != .lt then e10 := e10 + 1 else break
  let mut best : Option (Nat × Int) := none
  for k in [1:40] do
    let s : Int := e10 - (k - 1 : Nat)
    -- floor(v / 10^s)
    let (a, b) := if s ≥ 0 then (vn, vd * 10 ^ s.toNat) else (vn * 10 ^ s.natAbs, vd)
    let lo := a / b
    let exact := a % b == 0
    let mut cands : Array Nat := #[]
    if lo > 0 then
      let (n1, d1) := scale10 lo s
      if roundToBits f n1 d1 == target then cands := cands.push lo
    if !exact then
      let hi := lo + 1
      let (n2, d2) := scale10 hi s
      if roundToBits f n2 d2 == target then cands := cands.push hi
    if exact && lo > 0 && cands.isEmpty then cands := cands.push lo
    match cands with
    | #[c] => best := some (c, s); break
    | #[c1, c2] =>
      -- nearest: compare v - c1*10^s with c2*10^s - v, i.e. 2a vs (c1+c2) b
      let lhs := 2 * a
      let rhs := (c1 + c2) * b
      let c := if lhs < rhs then c1 else if lhs > rhs then c2 else (if c1 % 2 == 0 then c1 else c2)
      best := some (c, s); break
    | _ => pure ()
  let (c, s) := best.getD (q, 0)
  -- strip trailing zeros
  let mut c := c
  let mut s := s
  for _ in [0:40] do
    if c > 0 && c % 10 == 0 then
      c := c / 10
      s := s + 1
    else break
  return (c, s)

/-- The print format of docs/run.md for digits `ds` (no trailing zero) and
the exponent `e` of the first digit. -/
def formatDigits (neg : Bool) (ds : String) (e : Int) : String :=
  let sign := if neg then "-" else ""
  let k := ds.length
  let body :=
    if -4 ≤ e && e < 16 then
      if e ≥ 0 then
        let ip := e.toNat + 1
        if k ≤ ip then ds ++ String.ofList (List.replicate (ip - k) '0') ++ ".0"
        else (ds.take ip).toString ++ "." ++ (ds.drop ip).toString
      else "0." ++ String.ofList (List.replicate (e.natAbs - 1) '0') ++ ds
    else
      let mant := if k == 1 then ds else (ds.take 1).toString ++ "." ++ (ds.drop 1).toString
      mant ++ "e" ++ toString e
  sign ++ body

def showBits (f : FFormat) (bits : Nat) : String :=
  match decodeBits f bits with
  | .nan => "nan"
  | .inf neg => if neg then "-inf" else "inf"
  | .finite d =>
    if d.q == 0 then (if d.neg then "-0.0" else "0.0")
    else
      let (c, s) := shortestDigits f d.q d.e
      let ds := toString c
      formatDigits d.neg ds (s + (ds.length - 1 : Nat))

def showF64 (x : Float) : String := showBits fmt64 x.toBits.toNat
def showF32 (x : Float32) : String := showBits fmt32 x.toBits.toNat

def f64OfDecimal (neg : Bool) (mant : Nat) (exp : Int) : Float :=
  Float.ofBits (decimalToBits fmt64 neg mant exp).toUInt64

def f32OfDecimal (neg : Bool) (mant : Nat) (exp : Int) : Float32 :=
  Float32.ofBits (decimalToBits fmt32 neg mant exp).toUInt32

end Pirx.Run
