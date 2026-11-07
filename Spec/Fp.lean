import Spec.Image

/-! Pinned. IEEE 754 values as raw bits, and the operations that the guest model
(`Spec.Ppc`) and the host model (`Spec.Arm`) share.

`D` is a binary64 value and `S` a binary32 value. Arithmetic and the conversions
between the two formats use Lean's `Float` and `Float32`, whose operations are the
host's IEEE operations. On the AArch64 host they are the `fadd`, `fmul`, `fcvt`, ...
instructions under the default FPCR: round to nearest even, no flush to zero, and NaN
results chosen by the Arm pseudocode.

The guest model uses the same operations, so it differs from a real Gekko in these
documented ways: FPSCR rounding modes, exception flags and FPRF are not modeled (all
arithmetic rounds to nearest even); NaN payload and sign selection follow Arm; single
precision results are a binary64 result rounded once more to binary32 (as in Dolphin);
`fres` and `frsqrte` return correctly rounded values instead of the hardware estimates;
and `stfs` of a value below the binary32 normal range rounds instead of truncating.
Integer conversions and comparisons are defined on the bits. -/
namespace Spec.Fp

abbrev D := BitVec 64
abbrev S := BitVec 32

def toF (x : D) : Float := Float.ofBits (UInt64.ofBitVec x)
def ofF (f : Float) : D := f.toBits.toBitVec
def toF32 (x : S) : Float32 := Float32.ofBits (UInt32.ofBitVec x)
def ofF32 (f : Float32) : S := f.toBits.toBitVec

/-- `x * y + z` with a single rounding (C `fma`, AArch64 `fmadd`). -/
@[extern "fma"] opaque fmaF (x y z : Float) : Float

/-! Binary64 arithmetic (AArch64 `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fmadd` on D registers). -/
def add (a b : D) : D := ofF (toF a + toF b)
def sub (a b : D) : D := ofF (toF a - toF b)
def mul (a b : D) : D := ofF (toF a * toF b)
def div (a b : D) : D := ofF (toF a / toF b)
def sqrt (a : D) : D := ofF (toF a).sqrt
def fma (a b c : D) : D := ofF (fmaF (toF a) (toF b) (toF c))

/-! Binary32 arithmetic (the same instructions on S registers). -/
def addS (a b : S) : S := ofF32 (toF32 a + toF32 b)
def subS (a b : S) : S := ofF32 (toF32 a - toF32 b)
def mulS (a b : S) : S := ofF32 (toF32 a * toF32 b)
def divS (a b : S) : S := ofF32 (toF32 a / toF32 b)

/-- Round binary64 to binary32 (AArch64 `fcvt sd, dn`). -/
def toS (a : D) : S := ofF32 (toF a).toFloat32
/-- Widen binary32 to binary64 (AArch64 `fcvt dd, sn`; exact except that NaNs become quiet). -/
def ofS (a : S) : D := ofF (toF32 a).toFloat
/-- Round to binary32 precision, kept in binary64 format. -/
def roundS (a : D) : D := ofS (toS a)
/-- Signed 32-bit integer to binary64 (AArch64 `scvtf dd, wn`; exact). -/
def ofInt (i : W) : D := ofF (Float.ofInt i.toInt)
/-- Signed 32-bit integer to binary32 (AArch64 `scvtf sd, wn`). -/
def ofIntS (i : W) : S := ofF32 (Float32.ofInt i.toInt)

/-! Bit-level classification and sign operations. -/
def isNaN (a : D) : Bool := (a >>> 52).toNat % 2048 = 2047 && a.toNat % 2 ^ 52 ≠ 0
def isNaNS (a : S) : Bool := (a >>> 23).toNat % 256 = 255 && a.toNat % 2 ^ 23 ≠ 0
def signBit : D := 0x8000000000000000
def neg (a : D) : D := a ^^^ signBit
def abs (a : D) : D := a &&& ~~~signBit
def nabs (a : D) : D := a ||| signBit
def one : D := 0x3FF0000000000000
def zero : D := 0

/-- IEEE comparison result. -/
inductive Cmp where
  | lt | gt | eq | un
deriving DecidableEq

/-- Compare two binary64 values. Any NaN gives `un`; +0 and -0 are equal. -/
def cmp (a b : D) : Cmp :=
  if isNaN a || isNaN b then .un else
  let key := fun x : D => if x.msb then -(Int.ofNat (x.toNat % 2 ^ 63)) else Int.ofNat (x.toNat % 2 ^ 63)
  if key a < key b then .lt else if key b < key a then .gt else .eq

/-! Conversion to a 32-bit integer. The magnitude of a finite value `a` is
`(2^52 + frac) * 2^(exp - 1075)`, or below 1 when `exp = 0`. -/

/-- The magnitude of `a` rounded toward zero. -/
def truncMag (a : D) : Nat :=
  let e := (a >>> 52).toNat % 2048
  let m := 2 ^ 52 + a.toNat % 2 ^ 52
  if e = 0 then 0 else if 1075 ≤ e then m <<< (e - 1075) else m >>> (1075 - e)

/-- The magnitude of `a` rounded to nearest, ties to even. -/
def roundMag (a : D) : Nat :=
  let e := (a >>> 52).toNat % 2048
  let m := 2 ^ 52 + a.toNat % 2 ^ 52
  if e = 0 then 0 else if 1075 ≤ e then m <<< (e - 1075) else
  let k := 1075 - e
  let q := m >>> k
  let r := m % 2 ^ k
  if 2 * r > 2 ^ k ∨ (2 * r = 2 ^ k ∧ q % 2 = 1) then q + 1 else q

/-- Saturate a signed magnitude to a 32-bit integer. -/
def satInt (neg : Bool) (mag : Nat) : W :=
  if neg then BitVec.ofInt 32 (-(Int.ofNat (min mag (2 ^ 31))))
  else BitVec.ofNat 32 (min mag (2 ^ 31 - 1))

/-- AArch64 `fcvtzs wd, dn`: round toward zero, saturate, NaN gives 0. -/
def cvtzs (a : D) : W := if isNaN a then 0 else satInt a.msb (truncMag a)
/-- AArch64 `fcvtns wd, dn`: round to nearest even, saturate, NaN gives 0. -/
def cvtns (a : D) : W := if isNaN a then 0 else satInt a.msb (roundMag a)

/-! PowerPC single-precision loads and stores. -/

/-- `lfs`: widen exactly, keeping NaN payloads and signaling NaNs bit for bit. -/
def loadS (x : S) : D :=
  if isNaNS x then x.extractLsb' 31 1 ++ (0x7FF : BitVec 11) ++ x.extractLsb' 0 23 ++ (0 : BitVec 29)
  else ofS x

/-- `stfs`: select bits when the exponent is in the binary32 normal range, for zero,
infinity and NaN (PowerPC "no denormalization required" case); otherwise round. -/
def storeS (x : D) : S :=
  if 896 < (x >>> 52).toNat % 2048 ∨ x.toNat % 2 ^ 63 = 0 then
    x.extractLsb' 62 2 ++ x.extractLsb' 29 30
  else toS x

/-! Paired-single quantization. A scale field is a 6-bit two's complement number. -/

def scaleOf (bits : Nat) : Int := if bits < 32 then bits else (bits : Int) - 64
/-- `2^k` as binary32 bits, for `-64 < k < 64`. -/
def pow2S (k : Int) : S := BitVec.ofInt 32 ((127 + k) * 2 ^ 23)
/-- Dequantize an integer: `float(i) * 2^-scale` in binary32, then widen. -/
def dequant (i : W) (scale : Int) : D := ofS (mulS (ofIntS i) (pow2S (-scale)))
/-- Quantize: `float(x) * 2^scale` in binary32, convert toward zero, clamp to `[lo, hi]`. -/
def quant (x : D) (scale : Int) (lo hi : Int) : W :=
  let i := (cvtzs (ofS (mulS (toS x) (pow2S scale)))).toInt
  BitVec.ofInt 32 (max lo (min hi i))

end Spec.Fp
