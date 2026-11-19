import Spec.Arm.Instr
import Spec.Fp

/-! The AArch64 machine state and the operations that instructions apply to it. -/
namespace Spec.Arm
open Spec.Fp (D S)

structure State where
  x : Fin 32 → BitVec 64
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  /-- Low 64 bits of v0-v31. -/
  d : FReg → D
  /-- 32-bit context slots at x27. -/
  ctx : Fin 2048 → W
  /-- Guest memory at x28. -/
  mem : Mem

namespace State
/-- Read the W view of an operand. -/
def r (s : State) : RZ → W
  | .reg r => (s.x r.idx).setWidth 32
  | .zr => 0
/-- Write a W register: the upper 32 bits become zero. Writes to the zero register vanish. -/
def w (s : State) : RZ → W → State
  | .reg r, v => { s with x := fun i => if i = r.idx then v.setWidth 64 else s.x i }
  | .zr, _ => s
def wx (s : State) (d : Reg) (v : BitVec 64) : State :=
  { s with x := fun i => if i = d.idx then v else s.x i }
def flags (s : State) (n z c v : Bool) : State := { s with n, z, c, v }
/-- Read the X view of an operand. -/
def rx (s : State) : RZ → BitVec 64
  | .reg r => s.x r.idx
  | .zr => 0
/-- Write an X register. Writes to the zero register vanish. -/
def wx' (s : State) : RZ → BitVec 64 → State
  | .reg r, v => s.wx r v
  | .zr, _ => s
/-- Write the D view of a SIMD&FP register. -/
def wd (s : State) (d : FReg) (v : D) : State :=
  { s with d := fun i => if i = d then v else s.d i }
/-- Write the S view of a SIMD&FP register: bits 32-63 become zero. -/
def ws (s : State) (d : FReg) (v : S) : State := s.wd d (v.setWidth 64)
/-- The S view of a SIMD&FP register. -/
def rs (s : State) (n : FReg) : S := (s.d n).setWidth 32
end State

/-- AddWithCarry for 32-bit operands: the result and the N, Z, C, V flags. -/
def addWithCarry (a b : W) (cin : Bool) : W × Bool × Bool × Bool × Bool :=
  let u := a.toNat + b.toNat + cin.toNat
  let r := BitVec.ofNat 32 u
  (r, r.msb, decide (r = 0), decide (2 ^ 32 ≤ u), decide (r.toInt ≠ a.toInt + b.toInt + cin.toNat))

def Cond.holds (s : State) : Cond → Bool
  | .eq => s.z
  | .ne => !s.z
  | .hs => s.c
  | .lo => !s.c
  | .mi => s.n
  | .pl => !s.n
  | .vs => s.v
  | .vc => !s.v
  | .hi => s.c && !s.z
  | .ls => !(s.c && !s.z)
  | .ge => s.n == s.v
  | .lt => s.n != s.v
  | .gt => !s.z && s.n == s.v
  | .le => !(!s.z && s.n == s.v)

def Shift.apply : Shift → W → Nat → W
  | .lsl, v, k => v <<< k
  | .lsr, v, k => v >>> k
  | .asr, v, k => v.sshiftRight k
  | .ror, v, k => v.rotateRight k

def AShift.toShift : AShift → Shift
  | .lsl => .lsl
  | .lsr => .lsr
  | .asr => .asr

/-- DecodeBitMasks for 32-bit bitfield moves (N = 0): `(wmask, tmask)`. -/
def bfMasks (immr imms : Nat) : W × W :=
  let welem : W := BitVec.ofNat 32 (2 ^ (imms + 1) - 1)
  let d := (imms + 32 - immr) % 32
  let telem : W := BitVec.ofNat 32 (2 ^ (d + 1) - 1)
  (welem.rotateRight immr, telem)

/-- Little-endian guest memory accesses through x28. -/
def loadLE : Size → Mem → W → W
  | .b, m, a => (m a).setWidth 32
  | .h, m, a => (m (a + 1) ++ m a).setWidth 32
  | .w, m, a => m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

def storeLE : Size → Mem → W → W → Mem
  | .b, m, a, v => Mem.write8 m a (v.extractLsb' 0 8)
  | .h, m, a, v => Mem.write8 (Mem.write8 m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8)
  | .w, m, a, v =>
    Mem.write8 (Mem.write8 (Mem.write8 (Mem.write8 m a (v.extractLsb' 0 8)) (a + 1)
      (v.extractLsb' 8 8)) (a + 2) (v.extractLsb' 16 8)) (a + 3) (v.extractLsb' 24 8)

def LogOp.apply : LogOp → W → W → W
  | .and, a, b => a &&& b
  | .ands, a, b => a &&& b
  | .bic, a, b => a &&& ~~~b
  | .bics, a, b => a &&& ~~~b
  | .orr, a, b => a ||| b
  | .orn, a, b => a ||| ~~~b
  | .eor, a, b => a ^^^ b
  | .eon, a, b => a ^^^ ~~~b

def LogOp.setsFlags : LogOp → Bool
  | .ands | .bics => true
  | _ => false

/-- The value `csel` and its variants choose when the condition fails. -/
def CselOp.alt : CselOp → W → W
  | .csel, m => m
  | .csinc, m => m + 1
  | .csinv, m => ~~~m
  | .csneg, m => -m

/-- Sign-extending guest memory loads through x28. -/
def loadSE : SSize → Mem → W → W
  | .b, m, a => (m a).signExtend 32
  | .h, m, a => (m (a + 1) ++ m a).signExtend 32

def Shift.apply64 : Shift → BitVec 64 → Nat → BitVec 64
  | .lsl, v, k => v <<< k
  | .lsr, v, k => v >>> k
  | .asr, v, k => v.sshiftRight k
  | .ror, v, k => v.rotateRight k

def LogOp.apply64 : LogOp → BitVec 64 → BitVec 64 → BitVec 64
  | .and, a, b => a &&& b
  | .ands, a, b => a &&& b
  | .bic, a, b => a &&& ~~~b
  | .bics, a, b => a &&& ~~~b
  | .orr, a, b => a ||| b
  | .orn, a, b => a ||| ~~~b
  | .eor, a, b => a ^^^ b
  | .eon, a, b => a ^^^ ~~~b

/-- Little-endian 64-bit guest memory accesses through x28. -/
def loadLE64 (m : Mem) (a : W) : BitVec 64 :=
  m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

def storeLE64 (m : Mem) (a : W) (v : BitVec 64) : Mem :=
  (List.range 8).foldl (fun m k => Mem.write8 m (a + BitVec.ofNat 32 k) (v.extractLsb' (8 * k) 8)) m

def bswap64 (v : BitVec 64) : BitVec 64 :=
  bswap32 (v.extractLsb' 0 32) ++ bswap32 (v.extractLsb' 32 32)

/-- NZCV after `fcmp` (FPCompare). -/
def fcmpFlags : Fp.Cmp → Bool × Bool × Bool × Bool
  | .lt => (true, false, false, false)
  | .eq => (false, true, true, false)
  | .gt => (false, false, true, false)
  | .un => (false, false, true, true)

def FOp1.apply : FOp1 → D → D
  | .mov, x => x
  | .neg, x => Fp.neg x
  | .abs, x => Fp.abs x
  | .sqrt, x => Fp.sqrt x

def FOp2.apply : FOp2 → D → D → D
  | .add => Fp.add
  | .sub => Fp.sub
  | .mul => Fp.mul
  | .div => Fp.div

def FOp2.applyS : FOp2 → S → S → S
  | .add => Fp.addS
  | .sub => Fp.subS
  | .mul => Fp.mulS
  | .div => Fp.divS

/-- `n * m + a` and its negated forms (FPMulAdd with FPNeg operands). -/
def FOp3.apply : FOp3 → D → D → D → D
  | .madd, n, m, a => Fp.fma n m a
  | .msub, n, m, a => Fp.fma (Fp.neg n) m a
  | .nmadd, n, m, a => Fp.fma (Fp.neg n) m (Fp.neg a)
  | .nmsub, n, m, a => Fp.fma n m (Fp.neg a)

end Spec.Arm
