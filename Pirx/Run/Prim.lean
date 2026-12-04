/-
Interpreter: the native meaning of `nat`, the integer types, floats, `str`
and the `prim` functions (docs/run.md, "Numbers at run time", "Strings at run
time"; docs/elab.md, the `prim` tables of rounds 1 and 3).

A fixed-width integer is its residue modulo `2^bits` (two's complement for the
signed types), as in core's `Fin` encoding; each operation computes what the
kernel definition in core computes.
-/
import Pirx.Run.Code
import Pirx.Run.Float
import Pirx.Run.Kernel

namespace Pirx.Run

def intKindOf? (t : String) : Option IntKind :=
  match t with
  | "nat" => some .nat
  | "i8" => some (.fixed 8 true) | "i16" => some (.fixed 16 true)
  | "i32" => some (.fixed 32 true) | "i64" => some (.fixed 64 true)
  | "u8" => some (.fixed 8 false) | "u16" => some (.fixed 16 false)
  | "u32" => some (.fixed 32 false) | "u64" => some (.fixed 64 false)
  | _ => none

def fKindOf? (t : String) : Option FKind :=
  match t with
  | "f32" => some .f32
  | "f64" | "Real" => some .f64
  | _ => none

/-- Kernel names of the integer types and their widths. -/
def intTypeBits? (k : String) : Option Nat :=
  match k with
  | "I8" | "U8" => some 8
  | "I16" | "U16" => some 16
  | "I32" | "U32" => some 32
  | "I64" | "U64" => some 64
  | _ => none

def PrimOp.arity : PrimOp → Nat
  | .ineg _ | .ishow _ | .fneg _ | .fshow _ | .bshow | .slen | .natSucc | .natPred | .natIsZero
  | .intOfNat _ | .intToNat | .intKey _ | .intIsNeg _ | .intAbs _ | .intOfNeg _ => 1
  | .flit _ => 4
  | .kernel f => f.arity
  | _ => 2

/-- The native operation of a constant, by kernel name. -/
def nativeOf? (name : String) : Option PrimOp :=
  if name.startsWith "core.kernel:" then (KFn.ofName? (name.drop 12).toString).map .kernel
  else if name == "Kernel.empty" then some (.kernel .empty)
  else if name.startsWith "prim." then
    let rest := (name.drop 5).toString
    match rest.splitOn "_" with
    | [op, ty] =>
      match intKindOf? ty with
      | some k =>
        match op with
        | "add" => some (.iadd k) | "sub" => some (.isub k) | "mul" => some (.imul k)
        | "div" => some (.idiv k) | "mod" => some (.imod k) | "neg" => some (.ineg k)
        | "eq" => some (.ieq k) | "lt" => some (.ilt k) | "le" => some (.ile k)
        | "show" => some (.ishow k)
        | _ => none
      | none =>
        match fKindOf? ty with
        | some k =>
          match op with
          | "add" => some (.fadd k) | "sub" => some (.fsub k) | "mul" => some (.fmul k)
          | "div" => some (.fdiv k) | "neg" => some (.fneg k)
          | "eq" => some (.feq k) | "lt" => some (.flt k) | "le" => some (.fle k)
          | "show" => some (.fshow k)
          | _ => none
        | none =>
          match op, ty with
          | "eq", "bool" => some .beqBool
          | "show", "bool" => some .bshow
          | "append", "str" => some .sappend
          | "len", "str" => some .slen
          | "eq", "str" => some .seq
          | "lt", "str" => some .slt
          | "le", "str" => some .sle
          | _, _ => none
    | _ => none
  else
    match name with
    | "Nat.add" => some (.iadd .nat) | "Nat.sub" => some (.isub .nat) | "Nat.mul" => some (.imul .nat)
    | "Nat.div" => some (.idiv .nat) | "Nat.mod" => some (.imod .nat)
    | "Nat.beq" => some (.ieq .nat) | "Nat.ble" => some (.ile .nat) | "Nat.blt" => some .natBlt
    | "Nat.pred" => some .natPred | "Nat.isZero" => some .natIsZero
    | "Nat.pow" => some .natPow | "Nat.gcd" => some .natGcd | "Nat.land" => some .natLand
    | "Nat.lor" => some .natLor | "Nat.xor" => some .natXor
    | "Nat.shiftLeft" => some .natShl | "Nat.shiftRight" => some .natShr
    | "Fin.wrap" => some .finWrap
    | "F32.lit" => some (.flit .f32) | "F64.lit" => some (.flit .f64) | "Real.lit" => some (.flit .f64)
    | _ =>
      match name.splitOn "." with
      | [t, f] =>
        match intTypeBits? t with
        | some w =>
          match f with
          | "ofNat" => some (.intOfNat w) | "toNat" => some .intToNat | "key" => some (.intKey w)
          | "isNeg" => some (.intIsNeg w) | "abs" => some (.intAbs w) | "ofNeg" => some (.intOfNeg w)
          | "ofSigned" => some (.intOfSigned w)
          | _ => none
        | none => none
      | _ => none

/-! ### Integers -/

def wrapW (w : Nat) (x : Nat) : Nat := x % 2 ^ w

def isNegW (w x : Nat) : Bool := 2 ^ (w - 1) ≤ x
def absW (w x : Nat) : Nat := if isNegW w x then 2 ^ w - x else x
def ofNegW (w n : Nat) : Nat := wrapW w (2 ^ w - n)
def ofSignedW (w : Nat) (s : Bool) (n : Nat) : Nat := if s then ofNegW w n else wrapW w n
def keyW (w x : Nat) : Nat := (x + 2 ^ (w - 1)) % 2 ^ w

/-- The decimal text of an integer value. -/
def showInt (k : IntKind) (x : Nat) : String :=
  match k with
  | .fixed w true => if isNegW w x then "-" ++ toString (2 ^ w - x) else toString x
  | _ => toString x

/-- Byte-wise order of strings (a proper prefix is smaller). -/
def strLt (a b : String) : Bool :=
  let x := a.toUTF8
  let y := b.toUTF8
  Id.run do
    let n := Nat.min x.size y.size
    for i in [0:n] do
      let p := x[i]!
      let q := y[i]!
      if p < q then return true
      if p > q then return false
    return x.size < y.size

def getNat (v : Value) : Except String Nat :=
  match v with
  | .nat n => .ok n
  | v => .error s!"expected a number, got {v.kindName}"

def getBool (v : Value) : Except String Bool :=
  match v with
  | .ctor 0 _ => .ok false
  | .ctor 1 _ => .ok true
  | v => .error s!"expected a bool, got {v.kindName}"

def getStr (v : Value) : Except String String :=
  match v with
  | .str s => .ok s
  | v => .error s!"expected a string, got {v.kindName}"

def getF64 (v : Value) : Except String Float :=
  match v with
  | .f64 x => .ok x
  | v => .error s!"expected an f64, got {v.kindName}"

def getF32 (v : Value) : Except String Float32 :=
  match v with
  | .f32 x => .ok x
  | v => .error s!"expected an f32, got {v.kindName}"

def floatLit (k : FKind) (neg : Bool) (mant : Nat) (eneg : Bool) (exp : Nat) : Value :=
  let e : Int := if eneg then -(exp : Int) else exp
  match k with
  | .f64 => .f64 (f64OfDecimal neg mant e)
  | .f32 => .f32 (f32OfDecimal neg mant e)

def fbin (k : FKind) (a b : Value) (f64 : Float → Float → Float) (f32 : Float32 → Float32 → Float32) :
    Except String Value :=
  match k with
  | .f64 => return .f64 (f64 (← getF64 a) (← getF64 b))
  | .f32 => return .f32 (f32 (← getF32 a) (← getF32 b))

def fcmp (k : FKind) (a b : Value) (f64 : Float → Float → Bool) (f32 : Float32 → Float32 → Bool) :
    Except String Value :=
  match k with
  | .f64 => return .ofBool (f64 (← getF64 a) (← getF64 b))
  | .f32 => return .ofBool (f32 (← getF32 a) (← getF32 b))

/-- Apply a native operation to exactly `op.arity` arguments. -/
def applyPrim (op : PrimOp) (args : Array Value) : Except String Value := do
  if let .kernel f := op then return ← applyKernel f args
  let a := args[0]!
  let b := args[1]?.getD .erased
  match op with
  | .iadd .nat => return .nat ((← getNat a) + (← getNat b))
  | .iadd (.fixed w _) => return .nat (wrapW w ((← getNat a) + (← getNat b)))
  | .isub .nat => return .nat ((← getNat a) - (← getNat b))
  | .isub (.fixed w _) => return .nat (wrapW w ((← getNat a) + (2 ^ w - (← getNat b))))
  | .imul .nat => return .nat ((← getNat a) * (← getNat b))
  | .imul (.fixed w _) => return .nat (wrapW w ((← getNat a) * (← getNat b)))
  | .idiv .nat | .idiv (.fixed _ false) =>
    -- `nat` and unsigned: Lean's `/` already gives `x / 0 = 0`
    return .nat ((← getNat a) / (← getNat b))
  | .idiv (.fixed w true) =>
    let x ← getNat a
    let y ← getNat b
    return .nat (ofSignedW w (isNegW w x != isNegW w y) (absW w x / absW w y))
  | .imod .nat | .imod (.fixed _ false) => return .nat ((← getNat a) % (← getNat b))
  | .imod (.fixed w true) =>
    let x ← getNat a
    let y ← getNat b
    return .nat (ofSignedW w (isNegW w x) (absW w x % absW w y))
  | .ineg .nat => return .nat 0
  | .ineg (.fixed w _) => return .nat (ofNegW w (← getNat a))
  | .ieq _ => return .ofBool ((← getNat a) == (← getNat b))
  | .ilt (.fixed w true) => return .ofBool (keyW w (← getNat a) < keyW w (← getNat b))
  | .ilt _ => return .ofBool ((← getNat a) < (← getNat b))
  | .ile (.fixed w true) => return .ofBool (keyW w (← getNat a) ≤ keyW w (← getNat b))
  | .ile _ => return .ofBool ((← getNat a) ≤ (← getNat b))
  | .ishow k => return .str (showInt k (← getNat a))
  | .fadd k => fbin k a b (· + ·) (· + ·)
  | .fsub k => fbin k a b (· - ·) (· - ·)
  | .fmul k => fbin k a b (· * ·) (· * ·)
  | .fdiv k => fbin k a b (· / ·) (· / ·)
  | .fneg .f64 => return .f64 (Float.neg (← getF64 a))
  | .fneg .f32 => return .f32 (Float32.neg (← getF32 a))
  | .feq k => fcmp k a b Float.beq Float32.beq
  | .flt k => fcmp k a b (fun x y => decide (x < y)) (fun x y => decide (x < y))
  | .fle k => fcmp k a b (fun x y => decide (x ≤ y)) (fun x y => decide (x ≤ y))
  | .fshow .f64 => return .str (showF64 (← getF64 a))
  | .fshow .f32 => return .str (showF32 (← getF32 a))
  | .flit k =>
    return floatLit k (← getBool a) (← getNat b) (← getBool args[2]!) (← getNat args[3]!)
  | .beqBool => return .ofBool ((← getBool a) == (← getBool b))
  | .bshow => return .str (if ← getBool a then "true" else "false")
  | .sappend => return .str ((← getStr a) ++ (← getStr b))
  | .slen => return .nat (← getStr a).utf8ByteSize
  | .seq => return .ofBool ((← getStr a) == (← getStr b))
  | .slt => return .ofBool (strLt (← getStr a) (← getStr b))
  | .sle => do
    let x ← getStr a
    let y ← getStr b
    return .ofBool (x == y || strLt x y)
  | .natSucc => return .nat ((← getNat a) + 1)
  | .natPred => return .nat ((← getNat a) - 1)
  | .natIsZero => return .ofBool ((← getNat a) == 0)
  | .natBlt => return .ofBool ((← getNat a) < (← getNat b))
  | .natPow => return .nat ((← getNat a) ^ (← getNat b))
  | .natGcd => return .nat (Nat.gcd (← getNat a) (← getNat b))
  | .natLand => return .nat ((← getNat a) &&& (← getNat b))
  | .natLor => return .nat ((← getNat a) ||| (← getNat b))
  | .natXor => return .nat ((← getNat a) ^^^ (← getNat b))
  | .natShl => return .nat ((← getNat a) <<< (← getNat b))
  | .natShr => return .nat ((← getNat a) >>> (← getNat b))
  | .finWrap =>
    let n ← getNat a
    let x ← getNat b
    -- core's `Fin.wrap`: `x mod n` (its `0` branch is never taken for `n > 0`)
    return .nat (x % n)
  | .intOfNat w => return .nat (wrapW w (← getNat a))
  | .intToNat => return .nat (← getNat a)
  | .intKey w => return .nat (keyW w (← getNat a))
  | .intIsNeg w => return .ofBool (isNegW w (← getNat a))
  | .intAbs w => return .nat (absW w (← getNat a))
  | .intOfNeg w => return .nat (ofNegW w (← getNat a))
  | .intOfSigned w => return .nat (ofSignedW w (← getBool a) (← getNat b))
  | .kernel f => applyKernel f args

end Pirx.Run
