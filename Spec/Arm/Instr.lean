import Spec.Image

/-! The AArch64 instructions that recompiled blocks use, and the programs made of them.
`Spec.Arm` describes the model. -/
namespace Spec.Arm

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

end Spec.Arm
