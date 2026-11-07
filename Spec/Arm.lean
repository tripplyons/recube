import Spec.Image
import Spec.Fp

/-! Pinned. A model of the AArch64 subset that recompiled blocks use.

Each constructor of `Instr` prints as one real instruction (see `Spec.Render`), and its
semantics below follow the Arm Architecture Reference Manual pseudocode for that
instruction. Data instructions use the 32-bit W registers, except `smull`, `umull` and
`lsr64`. Writing a W register zeroes the upper 32 bits of the X register.

Fixed registers, which the model does not let a block name: x18 (reserved by macOS),
x27 (context base), x28 (guest memory base), x29, x30 (return address) and sp.
Guest memory is reached only through `[x28, wN, uxtw]` addressing and the context only
through `[x27, #imm]`, so the two regions are modeled separately.

SIMD&FP registers v0-v31 are modeled by their low 64 bits. Writing an S register zeroes
bits 32-63. Floating-point semantics come from `Spec.Fp` and assume the default FPCR,
which the runtime never changes. -/
namespace Spec.Arm
open Spec.Fp (D S)

/-- A register a block may use: x0-x17 and x19-x26. -/
structure Reg where
  idx : Fin 32
  ok : idx.val ≤ 26 ∧ idx.val ≠ 18
deriving DecidableEq

/-- A register operand where encoding 31 means the zero register. -/
inductive RZ where
  | reg (r : Reg)
  | zr
deriving DecidableEq

inductive Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
deriving DecidableEq

/-- Shifts allowed on the second operand of add and sub. -/
inductive AShift where
  | lsl | lsr | asr
deriving DecidableEq

/-- Shifts allowed on the second operand of logical instructions and in shift-by-register. -/
inductive Shift where
  | lsl | lsr | asr | ror
deriving DecidableEq

inductive LogOp where
  | and | bic | orr | orn | eor | eon | ands | bics
deriving DecidableEq

inductive BfOp where
  | sbfm | bfm | ubfm
deriving DecidableEq

inductive CselOp where
  | csel | csinc | csinv | csneg
deriving DecidableEq

/-- A SIMD&FP register. The dispatcher saves d8-d15, so blocks may use all of them. -/
abbrev FReg := Fin 32

inductive FOp1 where
  | mov | neg | abs | sqrt
deriving DecidableEq

inductive FOp2 where
  | add | sub | mul | div
deriving DecidableEq

inductive FOp3 where
  | madd | msub | nmadd | nmsub
deriving DecidableEq

inductive Size where
  | b | h | w
deriving DecidableEq

inductive SSize where
  | b | h
deriving DecidableEq

inductive Instr where
  /-- `movz wd, #imm, lsl #(16*hw)` -/
  | movz (d : Reg) (imm : BitVec 16) (hw : Bool)
  /-- `movn wd, #imm, lsl #(16*hw)` -/
  | movn (d : Reg) (imm : BitVec 16) (hw : Bool)
  /-- `movk wd, #imm, lsl #(16*hw)` -/
  | movk (d : Reg) (imm : BitVec 16) (hw : Bool)
  /-- `add wd, wn, #imm, lsl #(12*sh)` -/
  | addImm (d n : Reg) (imm : BitVec 12) (sh : Bool)
  /-- `sub wd, wn, #imm, lsl #(12*sh)` -/
  | subImm (d n : Reg) (imm : BitVec 12) (sh : Bool)
  /-- `adds wd, wn, #imm, lsl #(12*sh)`; `cmn` when `d` is the zero register -/
  | addsImm (d : RZ) (n : Reg) (imm : BitVec 12) (sh : Bool)
  /-- `subs wd, wn, #imm, lsl #(12*sh)`; `cmp` when `d` is the zero register -/
  | subsImm (d : RZ) (n : Reg) (imm : BitVec 12) (sh : Bool)
  /-- `add`/`adds wd, wn, wm, <sh> #amt` -/
  | addReg (flags : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32)
  /-- `sub`/`subs wd, wn, wm, <sh> #amt` -/
  | subReg (flags : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32)
  /-- `adc`/`adcs wd, wn, wm` -/
  | adc (flags : Bool) (d n m : RZ)
  /-- `sbc`/`sbcs wd, wn, wm` -/
  | sbc (flags : Bool) (d n m : RZ)
  /-- `and`, `bic`, `orr`, `orn`, `eor`, `eon`, `ands`, `bics wd, wn, wm, <sh> #amt` -/
  | log (op : LogOp) (d n m : RZ) (sh : Shift) (amt : Fin 32)
  /-- `lslv`, `lsrv`, `asrv`, `rorv wd, wn, wm` -/
  | shiftv (sh : Shift) (d n m : RZ)
  /-- `sbfm`, `bfm`, `ubfm wd, wn, #immr, #imms` -/
  | bf (op : BfOp) (d n : RZ) (immr imms : Fin 32)
  /-- `extr wd, wn, wm, #lsb` -/
  | extr (d n m : RZ) (lsb : Fin 32)
  /-- `csel`, `csinc`, `csinv`, `csneg wd, wn, wm, cond` -/
  | csel (op : CselOp) (d n m : RZ) (c : Cond)
  /-- `madd wd, wn, wm, wa` -/
  | madd (d n m a : RZ)
  /-- `msub wd, wn, wm, wa` -/
  | msub (d n m a : RZ)
  /-- `smull xd, wn, wm` -/
  | smull (d : Reg) (n m : RZ)
  /-- `umull xd, wn, wm` -/
  | umull (d : Reg) (n m : RZ)
  /-- `lsr xd, xn, #amt` -/
  | lsr64 (d n : Reg) (amt : Fin 64)
  /-- `udiv wd, wn, wm` -/
  | udiv (d n m : RZ)
  /-- `sdiv wd, wn, wm` -/
  | sdiv (d n m : RZ)
  /-- `clz wd, wn` -/
  | clz (d n : RZ)
  /-- `rev wd, wn` -/
  | rev (d n : RZ)
  /-- `ldrb`, `ldrh`, `ldr wd, [x28, wa, uxtw]` -/
  | ldrG (sz : Size) (d a : Reg)
  /-- `ldrsb`, `ldrsh wd, [x28, wa, uxtw]` -/
  | ldrsG (sz : SSize) (d a : Reg)
  /-- `strb`, `strh`, `str ws, [x28, wa, uxtw]` -/
  | strG (sz : Size) (s : RZ) (a : Reg)
  /-- `ldr wd, [x27, #(4*slot)]` -/
  | ldrC (d : Reg) (slot : Fin 2048)
  /-- `str ws, [x27, #(4*slot)]` -/
  | strC (s : RZ) (slot : Fin 2048)
  /-- `ldr dd, [x27, #(8*k)]`: the context words `2k` (low half) and `2k+1` -/
  | fldrC (d : FReg) (k : Fin 1024)
  /-- `str dn, [x27, #(8*k)]` -/
  | fstrC (n : FReg) (k : Fin 1024)
  /-- `fmov dd, xn` -/
  | fmovDX (d : FReg) (n : RZ)
  /-- `fmov xd, dn` -/
  | fmovXD (d : Reg) (n : FReg)
  /-- `fmov sd, wn` -/
  | fmovSW (d : FReg) (n : RZ)
  /-- `fmov wd, sn` -/
  | fmovWS (d : Reg) (n : FReg)
  /-- `fmov`, `fneg`, `fabs`, `fsqrt dd, dn` -/
  | fop1 (op : FOp1) (d n : FReg)
  /-- `fadd`, `fsub`, `fmul`, `fdiv dd, dn, dm`, or on S registers when `dbl` is false -/
  | fop2 (op : FOp2) (dbl : Bool) (d n m : FReg)
  /-- `fmadd`, `fmsub`, `fnmadd`, `fnmsub dd, dn, dm, da` -/
  | fop3 (op : FOp3) (d n m a : FReg)
  /-- `fcvt sd, dn` -/
  | fcvtSD (d n : FReg)
  /-- `fcvt dd, sn` -/
  | fcvtDS (d n : FReg)
  /-- `fcmp dn, dm` -/
  | fcmp (n m : FReg)
  /-- `fcmp dn, #0.0` -/
  | fcmpZ (n : FReg)
  /-- `fcsel dd, dn, dm, cond` -/
  | fcsel (d n m : FReg) (c : Cond)
  /-- `fcvtzs wd, dn`, or `fcvtzs wd, sn` when `dbl` is false -/
  | fcvtzs (d : RZ) (n : FReg) (dbl : Bool)
  /-- `fcvtns wd, dn` -/
  | fcvtns (d : RZ) (n : FReg)
  /-- `scvtf dd, wn`, or `scvtf sd, wn` when `dbl` is false -/
  | scvtf (d : FReg) (n : RZ) (dbl : Bool)
  /-- 64-bit `and`, `bic`, `orr`, `orn`, `eor`, `eon`, `ands`, `bics xd, xn, xm, <sh> #amt` -/
  | log64 (op : LogOp) (d n m : RZ) (sh : Shift) (amt : Fin 64)
  /-- `movz xd, #imm, lsl #(16*hw)` -/
  | movz64 (d : Reg) (imm : BitVec 16) (hw : Fin 4)
  /-- `movk xd, #imm, lsl #(16*hw)` -/
  | movk64 (d : Reg) (imm : BitVec 16) (hw : Fin 4)
  /-- `rev xd, xn` -/
  | rev64 (d n : Reg)
  /-- `ldr xd, [x28, wa, uxtw]` -/
  | ldrG64 (d a : Reg)
  /-- `str xs, [x28, wa, uxtw]` -/
  | strG64 (src : RZ) (a : Reg)
  /-- `b` to instruction `target` of the same block -/
  | b (target : Nat)
  /-- `b.cond` to instruction `target` of the same block -/
  | bcond (c : Cond) (target : Nat)
  /-- `cbz` (or `cbnz` when `nz`) to instruction `target` of the same block -/
  | cbz (nz : Bool) (r : Reg) (target : Nat)
  /-- `tbz` (or `tbnz` when `nz`) on bit `bit`, to instruction `target` of the same block -/
  | tbz (nz : Bool) (r : Reg) (bit : Fin 32) (target : Nat)
  /-- `b` to the first instruction of block `blk` -/
  | jmp (blk : Nat)
  /-- `ret` to the dispatcher -/
  | exit
deriving DecidableEq

/-- Recompiled code for the guest address `entry`. -/
structure Block where
  entry : W
  code : Array Instr

structure Program where
  blocks : Array Block

def Program.fetch (p : Program) (blk i : Nat) : Option Instr := do
  let b ← p.blocks[blk]?
  b.code[i]?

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

/-- Semantics of the data instructions. Branches and `exit` return `none`. -/
def exec (ins : Instr) (s : State) : Option State :=
  let setRes := fun (d : RZ) (p : W × Bool × Bool × Bool × Bool) (fl : Bool) =>
    let s' := s.w d p.1
    if fl then s'.flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s'
  match ins with
  | .movz d imm hw => some (s.w (.reg d) (imm.setWidth 32 <<< (if hw then 16 else 0)))
  | .movn d imm hw => some (s.w (.reg d) (~~~(imm.setWidth 32 <<< (if hw then 16 else 0))))
  | .movk d imm hw =>
    let sh := if hw then 16 else 0
    let old := s.r (.reg d)
    some (s.w (.reg d) ((old &&& ~~~((0xFFFF : W) <<< sh)) ||| (imm.setWidth 32 <<< sh)))
  | .addImm d n imm sh =>
    some (s.w (.reg d) (s.r (.reg n) + (imm.setWidth 32 <<< (if sh then 12 else 0))))
  | .subImm d n imm sh =>
    some (s.w (.reg d) (s.r (.reg n) - (imm.setWidth 32 <<< (if sh then 12 else 0))))
  | .addsImm d n imm sh =>
    some (setRes d (addWithCarry (s.r (.reg n)) (imm.setWidth 32 <<< (if sh then 12 else 0)) false) true)
  | .subsImm d n imm sh =>
    some (setRes d (addWithCarry (s.r (.reg n)) (~~~(imm.setWidth 32 <<< (if sh then 12 else 0))) true) true)
  | .addReg fl d n m sh amt =>
    some (setRes d (addWithCarry (s.r n) (sh.toShift.apply (s.r m) amt.val) false) fl)
  | .subReg fl d n m sh amt =>
    some (setRes d (addWithCarry (s.r n) (~~~(sh.toShift.apply (s.r m) amt.val)) true) fl)
  | .adc fl d n m => some (setRes d (addWithCarry (s.r n) (s.r m) s.c) fl)
  | .sbc fl d n m => some (setRes d (addWithCarry (s.r n) (~~~(s.r m)) s.c) fl)
  | .log op d n m sh amt =>
    let r := op.apply (s.r n) (sh.apply (s.r m) amt.val)
    let s' := s.w d r
    some (if op.setsFlags then s'.flags r.msb (decide (r = 0)) false false else s')
  | .shiftv sh d n m => some (s.w d (sh.apply (s.r n) ((s.r m).toNat % 32)))
  | .bf op d n immr imms =>
    let (wmask, tmask) := bfMasks immr.val imms.val
    let src := s.r n
    let dst : W := if op = .bfm then s.r d else 0
    let bot := (dst &&& ~~~wmask) ||| (src.rotateRight immr.val &&& wmask)
    let top : W := if op = .sbfm then (if src.getLsbD imms.val then BitVec.allOnes 32 else 0) else dst
    some (s.w d ((top &&& ~~~tmask) ||| (bot &&& tmask)))
  | .extr d n m lsb => some (s.w d (((s.r n ++ s.r m) >>> lsb.val).setWidth 32))
  | .csel op d n m c => some (s.w d (if c.holds s then s.r n else op.alt (s.r m)))
  | .madd d n m a => some (s.w d (s.r a + s.r n * s.r m))
  | .msub d n m a => some (s.w d (s.r a - s.r n * s.r m))
  | .smull d n m => some (s.wx d (BitVec.ofInt 64 ((s.r n).toInt * (s.r m).toInt)))
  | .umull d n m => some (s.wx d (BitVec.ofNat 64 ((s.r n).toNat * (s.r m).toNat)))
  | .lsr64 d n amt => some (s.wx d (s.x n.idx >>> amt.val))
  | .udiv d n m => some (s.w d (if s.r m = 0 then 0 else s.r n / s.r m))
  | .sdiv d n m =>
    some (s.w d (if s.r m = 0 then 0 else BitVec.ofInt 32 ((s.r n).toInt.tdiv (s.r m).toInt)))
  | .clz d n =>
    let v := s.r n
    some (s.w d (if v = 0 then 32 else BitVec.ofNat 32 (31 - Nat.log2 v.toNat)))
  | .rev d n => some (s.w d (bswap32 (s.r n)))
  | .ldrG sz d a => some (s.w (.reg d) (loadLE sz s.mem (s.r (.reg a))))
  | .ldrsG sz d a => some (s.w (.reg d) (loadSE sz s.mem (s.r (.reg a))))
  | .strG sz src a => some { s with mem := storeLE sz s.mem (s.r (.reg a)) (s.r src) }
  | .ldrC d slot => some (s.w (.reg d) (s.ctx slot))
  | .strC src slot => some { s with ctx := fun i => if i = slot then s.r src else s.ctx i }
  | .fldrC d k =>
    some (s.wd d (s.ctx ⟨2 * k.val + 1, by omega⟩ ++ s.ctx ⟨2 * k.val, by omega⟩))
  | .fstrC n k =>
    let v := s.d n
    some { s with ctx := fun i =>
      if i.val = 2 * k.val then v.extractLsb' 0 32
      else if i.val = 2 * k.val + 1 then v.extractLsb' 32 32 else s.ctx i }
  | .fmovDX d n => some (s.wd d (s.rx n))
  | .fmovXD d n => some (s.wx d (s.d n))
  | .fmovSW d n => some (s.ws d (s.r n))
  | .fmovWS d n => some (s.w (.reg d) (s.rs n))
  | .fop1 op d n => some (s.wd d (op.apply (s.d n)))
  | .fop2 op dbl d n m =>
    some (if dbl then s.wd d (op.apply (s.d n) (s.d m)) else s.ws d (op.applyS (s.rs n) (s.rs m)))
  | .fop3 op d n m a => some (s.wd d (op.apply (s.d n) (s.d m) (s.d a)))
  | .fcvtSD d n => some (s.ws d (Fp.toS (s.d n)))
  | .fcvtDS d n => some (s.wd d (Fp.ofS (s.rs n)))
  | .fcmp n m => let f := fcmpFlags (Fp.cmp (s.d n) (s.d m)); some (s.flags f.1 f.2.1 f.2.2.1 f.2.2.2)
  | .fcmpZ n => let f := fcmpFlags (Fp.cmp (s.d n) Fp.zero); some (s.flags f.1 f.2.1 f.2.2.1 f.2.2.2)
  | .fcsel d n m c => some (s.wd d (if c.holds s then s.d n else s.d m))
  | .fcvtzs d n dbl => some (s.w d (Fp.cvtzs (if dbl then s.d n else Fp.ofS (s.rs n))))
  | .fcvtns d n => some (s.w d (Fp.cvtns (s.d n)))
  | .scvtf d n dbl => some (if dbl then s.wd d (Fp.ofInt (s.r n)) else s.ws d (Fp.ofIntS (s.r n)))
  | .log64 op d n m sh amt =>
    let r := op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val)
    let s' := s.wx' d r
    some (if op.setsFlags then s'.flags r.msb (decide (r = 0)) false false else s')
  | .movz64 d imm hw => some (s.wx d (imm.setWidth 64 <<< (16 * hw.val)))
  | .movk64 d imm hw =>
    let sh := 16 * hw.val
    some (s.wx d ((s.x d.idx &&& ~~~((0xFFFF : BitVec 64) <<< sh)) ||| (imm.setWidth 64 <<< sh)))
  | .rev64 d n => some (s.wx d (bswap64 (s.x n.idx)))
  | .ldrG64 d a => some (s.wx d (loadLE64 s.mem (s.r (.reg a))))
  | .strG64 src a => some { s with mem := storeLE64 s.mem (s.r (.reg a)) (s.rx src) }
  | .b _ | .bcond _ _ | .cbz _ _ _ | .tbz _ _ _ _ | .jmp _ | .exit => none

/-- Where control goes after instruction `i` of block `blk`. `none` for `exit`. -/
def next (ins : Instr) (blk i : Nat) (s : State) : Option (Nat × Nat × State) :=
  match ins with
  | .b t => some (blk, t, s)
  | .bcond c t => some (blk, if c.holds s then t else i + 1, s)
  | .cbz nz r t => some (blk, if decide (s.r (.reg r) ≠ 0) == nz then t else i + 1, s)
  | .tbz nz r bit t => some (blk, if (s.r (.reg r)).getLsbD bit.val == nz then t else i + 1, s)
  | .jmp j => some (j, 0, s)
  | .exit => none
  | ins => (exec ins s).map fun s' => (blk, i + 1, s')

/-- `Run p blk i s t`: execution from instruction `i` of block `blk` in state `s`
reaches an `exit` in state `t`. Running off the end of a block has no rule. -/
inductive Run (p : Program) : Nat → Nat → State → State → Prop where
  | exit : p.fetch blk i = some .exit → Run p blk i s s
  | step : p.fetch blk i = some ins → next ins blk i s = some (blk', i', s') →
      Run p blk' i' s' t → Run p blk i s t

end Spec.Arm
