import Spec
import Impl.Regs

/-! The guest context as recompiled code sees it: the slot of each guest register, the
register fields of an instruction word, and the short sequences every translation uses. -/
namespace Impl
open Spec Arm

/-- Context slot of GPR `i`. -/
def gslot (i : Fin 32) : Fin 2048 := ⟨i.val, by omega⟩

abbrev slotCR : Fin 2048 := 32
abbrev slotXER : Fin 2048 := 33
abbrev slotLR : Fin 2048 := 34
abbrev slotCTR : Fin 2048 := 35
abbrev slotPC : Fin 2048 := 36
abbrev slotStatus : Fin 2048 := 37
abbrev slotFPSCR : Fin 2048 := 38
abbrev slotMSR : Fin 2048 := 39

def ldg (r : Reg) (i : Fin 32) : Instr := .ldrC r (gslot i)
def stg (i : Fin 32) (r : Reg) : Instr := .strC (.reg r) (gslot i)
def lsl0 (op : LogOp) (d n m : Reg) : Instr := .log op (.reg d) (.reg n) (.reg m) .lsl 0
/-- `d := 0 ||| ~~~n` -/
def notR (d n : Reg) : Instr := .log .orn (.reg d) .zr (.reg n) .lsl 0

/-- Load the constant `v` into `d`, using one instruction when `v` fits in 16 bits,
shifted 16 bits, or their bitwise complements. -/
def movi (d : Reg) (v : W) : List Instr :=
  let lo := v.extractLsb' 0 16
  let hi := v.extractLsb' 16 16
  if hi = 0 then [.movz d lo false]
  else if lo = 0 then [.movz d hi true]
  else if hi = 0xFFFF then [.movn d (~~~lo) false]
  else if lo = 0xFFFF then [.movn d (~~~hi) true]
  else [.movz d lo false, .movk d hi true]

/-- `d := n + v`, using an immediate add/sub when `v` fits in 12 bits (unshifted or shifted
by 12). Clobbers `tmp` only in the fallback case. -/
def addConst (d n tmp : Reg) (v : W) : List Instr :=
  if v = 0 then if d = n then [] else [lsl0 .orr d n n]
  else if v.toNat < 4096 then [.addImm d n (v.extractLsb' 0 12) false]
  else if (-v).toNat < 4096 then [.subImm d n ((-v).extractLsb' 0 12) false]
  else if v.toNat % 4096 = 0 && v.toNat < 4096 * 4096 then [.addImm d n (v.extractLsb' 12 12) true]
  else if (-v).toNat % 4096 = 0 && (-v).toNat < 4096 * 4096 then [.subImm d n ((-v).extractLsb' 12 12) true]
  else movi tmp v ++ [.addReg false (.reg d) (.reg n) (.reg tmp) .lsl 0]

/-- `pc := pc + 4`. -/
def advance : List Instr :=
  [.ldrC x3 slotPC, .addImm x3 x3 4 false, .strC (.reg x3) slotPC]

def rA (w : W) : Fin 32 := Ppc.reg (fld w 11 15)
def rB (w : W) : Fin 32 := Ppc.reg (fld w 16 20)
def rD (w : W) : Fin 32 := Ppc.reg (fld w 6 10)

/-- `r := (rA|0)`. -/
def ldA0 (r : Reg) (w : W) : List Instr :=
  if fld w 11 15 = 0 then [.movz r 0 false] else [ldg r (rA w)]

/-- Context slot of SPR `k`, for `k < 1024`. -/
def sprK (k : Nat) : Fin 2048 := Fin.ofNat 2048 (1024 + k)

/-- SPR slot for mfspr/mtspr. -/
def sprSlot (spr : Nat) : Fin 2048 :=
  match spr with
  | 1 => slotXER
  | 8 => slotLR
  | 9 => slotCTR
  | k => Fin.ofNat 2048 (1024 + k)

/-- Context slot of segment register `i`. -/
def srSlot (i : Nat) : Fin 2048 := Fin.ofNat 2048 (40 + i % 16)

/-- The guest needs its environment: status 3, PC unchanged. -/
def needEnv : List Instr := [.movz x3 3 false, .strC (.reg x3) slotStatus]
/-- An invalid instruction: status 2, PC kept. -/
def faultCode : List Instr := [.movz x3 2 false, .strC (.reg x3) slotStatus]

/-! ## Floating-point registers

Guest FPR `i` keeps paired-single slot 0 in context words `64 + 2i` (low) and
`65 + 2i` (high), so it is the 8-byte slot `32 + i`; slot 1 is the 8-byte slot `64 + i`. -/

def rC (w : W) : Fin 32 := Ppc.reg (fld w 21 25)
def ps0K (i : Fin 32) : Fin 1024 := ⟨32 + i.val, by omega⟩
def ps1K (i : Fin 32) : Fin 1024 := ⟨64 + i.val, by omega⟩
/-- Context word of the low or high half of slot 0 of FPR `i`. -/
def ps0Lo (i : Fin 32) : Fin 2048 := ⟨64 + 2 * i.val, by omega⟩
def ps0Hi (i : Fin 32) : Fin 2048 := ⟨65 + 2 * i.val, by omega⟩
def ldF (d : FReg) (i : Fin 32) : Instr := .fldrC d (ps0K i)
def stF (i : Fin 32) (n : FReg) : Instr := .fstrC n (ps0K i)
def stF1 (i : Fin 32) (n : FReg) : Instr := .fstrC n (ps1K i)

end Impl
