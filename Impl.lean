import Spec
import Impl.Regs
import Std.Data.HashSet
import Std.Data.HashMap

/-! Editable. The recompiler: Gekko machine code to AArch64 blocks.

This version emits one block per instruction. Each block loads its operands from the
context, computes the result with AArch64 operations that mirror `Spec.Ppc.exec`, stores
the results, and returns to the dispatcher. -/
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

/-- Load the constant `v` into `d`. -/
def movi (d : Reg) (v : W) : List Instr :=
  [.movz d (v.extractLsb' 0 16) false, .movk d (v.extractLsb' 16 16) true]

/-- `pc := pc + 4`. -/
def advance : List Instr :=
  [.ldrC x3 slotPC, .addImm x3 x3 4 false, .strC (.reg x3) slotPC]

def rA (w : W) : Fin 32 := Ppc.reg (fld w 11 15)
def rB (w : W) : Fin 32 := Ppc.reg (fld w 16 20)
def rD (w : W) : Fin 32 := Ppc.reg (fld w 6 10)

/-- `r := (rA|0)`. -/
def ldA0 (r : Reg) (w : W) : List Instr :=
  if fld w 11 15 = 0 then [.movz r 0 false] else [ldg r (rA w)]

/-- Replace CR field `f` with LT, GT, EQ from the flags of a preceding compare and
XER[SO]. Clobbers x5-x12. -/
def crTail (f : Nat) (signed : Bool) : List Instr :=
  let sh := 28 - 4 * f
  movi x5 8 ++ [.csel .csel (.reg x6) (.reg x5) .zr (if signed then .lt else .lo)] ++
  movi x5 4 ++ [.csel .csel (.reg x7) (.reg x5) .zr (if signed then .gt else .hi)] ++
  movi x5 2 ++ [.csel .csel (.reg x8) (.reg x5) .zr .eq,
    .ldrC x9 slotXER, .log .orr (.reg x10) .zr (.reg x9) .lsr 31,
    lsl0 .orr x6 x6 x7, lsl0 .orr x6 x6 x8, lsl0 .orr x6 x6 x10,
    .ldrC x11 slotCR] ++
  movi x12 (~~~((0xF : W) <<< sh)) ++ [lsl0 .and x11 x11 x12] ++
  movi x12 0xF ++ [lsl0 .and x6 x6 x12,
    .log .orr (.reg x11) (.reg x11) (.reg x6) .lsl (Fin.ofNat 32 sh),
    .strC (.reg x11) slotCR]

/-- Replace CR field `f` with the comparison of `a` and `b` and XER[SO]. -/
def crCompare (f : Nat) (signed : Bool) (a : Reg) (b : RZ) : List Instr :=
  .subReg true .zr (.reg a) b .lsl 0 :: crTail f signed

/-- CR0 update of a record form, when `rc`. -/
def rec0 (w : W) (r : Reg) : List Instr :=
  if fld w 31 31 = 1 then crCompare 0 true r .zr else []

/-- `XER[CA] := (x6 ≠ 0)`, where x6 holds 0 or 1. -/
def setCa : List Instr :=
  [.ldrC x9 slotXER] ++ movi x10 (~~~(0x20000000 : W)) ++
  [lsl0 .and x9 x9 x10, .log .orr (.reg x9) (.reg x9) (.reg x6) .lsl 29, .strC (.reg x9) slotXER]

/-- `x6 := C ? 1 : 0` from the carry flag. -/
def carryToX6 : List Instr := movi x5 1 ++ [.csel .csel (.reg x6) (.reg x5) .zr .hs]

/-- `x0 := rotl(x4, sh)`. -/
def rotl (sh : Nat) : List Instr :=
  movi x5 (BitVec.ofNat 32 ((32 - sh) % 32)) ++ [.shiftv .ror (.reg x0) (.reg x4) (.reg x5)]

/-- Conditional branch to the address in x6. Reads PC into x3 first. -/
def branch (bo bi : Nat) (lk : Bool) : List Instr :=
  [.addImm x7 x3 4 false] ++
  (if bo &&& 4 = 0 then [.ldrC x5 slotCTR, .subImm x5 x5 1 false, .strC (.reg x5) slotCTR] else []) ++
  (if bo &&& 16 = 0 then
    [.ldrC x9 slotCR] ++ movi x10 ((1 : W) <<< (31 - bi)) ++
    [.log .ands .zr (.reg x9) (.reg x10) .lsl 0,
     .csel .csel (.reg x6) (.reg x6) (.reg x7) (if bo &&& 8 = 0 then .eq else .ne)]
   else []) ++
  (if bo &&& 4 = 0 then
    [.subsImm .zr x5 0 false,
     .csel .csel (.reg x6) (.reg x6) (.reg x7) (if bo &&& 2 = 0 then .ne else .eq)]
   else []) ++
  (if lk then [.strC (.reg x7) slotLR] else []) ++
  [.strC (.reg x6) slotPC]

/-- Effective address of a D-form access into x1. -/
def eaD (w : W) (upd : Bool) : List Instr :=
  (if upd then [ldg x1 (rA w)] else ldA0 x1 w) ++ movi x2 (Ppc.simm w) ++
  [.addReg false (.reg x1) (.reg x1) (.reg x2) .lsl 0]

/-- Effective address of an X-form access into x1. -/
def eaX (w : W) (upd : Bool) : List Instr :=
  (if upd then [ldg x1 (rA w)] else ldA0 x1 w) ++ [ldg x2 (rB w)] ++
  [.addReg false (.reg x1) (.reg x1) (.reg x2) .lsl 0]

/-- Load a value into x0 from the address in x1: a word, a byte, a halfword, a
sign-extended halfword, or a byte-reversed halfword or word. -/
def loadVal (sz : Nat) : Option (List Instr) :=
  match sz with
  | 4 => some [.ldrG .w x0 x1, .rev (.reg x0) (.reg x0)]
  | 1 => some [.ldrG .b x0 x1]
  | 2 => some [.ldrG .h x0 x1, .rev (.reg x0) (.reg x0), .log .orr (.reg x0) .zr (.reg x0) .lsr 16]
  | 3 => some [.ldrG .h x0 x1, .rev (.reg x0) (.reg x0), .log .orr (.reg x0) .zr (.reg x0) .asr 16]
  | 5 => some [.ldrG .h x0 x1]
  | 6 => some [.ldrG .w x0 x1]
  | _ => none

/-- Store x4 to the address in x1: a word, a byte, a halfword, or a byte-reversed
halfword or word. -/
def storeVal (sz : Nat) : Option (List Instr) :=
  match sz with
  | 4 => some [.rev (.reg x4) (.reg x4), .strG .w (.reg x4) x1]
  | 1 => some [.strG .b (.reg x4) x1]
  | 2 => some [.rev (.reg x4) (.reg x4), .log .orr (.reg x4) .zr (.reg x4) .lsr 16, .strG .h (.reg x4) x1]
  | 5 => some [.strG .h (.reg x4) x1]
  | 6 => some [.strG .w (.reg x4) x1]
  | _ => none

/-- `x7 := f(x5, x6)` for a CR logical operation on 0/1 values. -/
def crOp (xo : Nat) : Option (List Instr) :=
  let one := movi x12 1
  match xo with
  | 257 => some [lsl0 .and x7 x5 x6]
  | 449 => some [lsl0 .orr x7 x5 x6]
  | 193 => some [lsl0 .eor x7 x5 x6]
  | 225 => some (one ++ [lsl0 .and x7 x5 x6, lsl0 .eor x7 x7 x12])
  | 33 => some (one ++ [lsl0 .orr x7 x5 x6, lsl0 .eor x7 x7 x12])
  | 289 => some (one ++ [lsl0 .eor x7 x5 x6, lsl0 .eor x7 x7 x12])
  | 129 => some [lsl0 .bic x7 x5 x6]
  | 417 => some (one ++ [lsl0 .eor x6 x6 x12, lsl0 .orr x7 x5 x6])
  | _ => none

/-- Context slot of SPR `k`, for `k < 1024`. -/
def sprK (k : Nat) : Fin 2048 := Fin.ofNat 2048 (1024 + k)

/-- `rfi`: MSR from SRR1 under the mask the spec names, PC from SRR0. -/
def rfiCode : List Instr :=
  [.ldrC x0 slotMSR, .ldrC x1 (sprK 27)] ++ movi x2 0x87C0FF73 ++
  [lsl0 .bic x0 x0 x2, lsl0 .and x1 x1 x2, lsl0 .orr x0 x0 x1] ++ movi x2 0x00040000 ++
  [lsl0 .bic x0 x0 x2, .strC (.reg x0) slotMSR, .ldrC x3 (sprK 26)] ++ movi x2 (~~~3) ++
  [lsl0 .and x3 x3 x2, .strC (.reg x3) slotPC]

/-- Opcode 19: branches to LR/CTR, CR logic, isync, rfi. -/
def tr19 (w : W) : Option (List Instr) :=
  let bo := fld w 6 10
  let bi := fld w 11 15
  let lk := fld w 31 31 = 1
  match fld w 21 30 with
  | 16 => some ([.ldrC x3 slotPC, .ldrC x6 slotLR] ++ movi x2 (~~~3) ++ [lsl0 .and x6 x6 x2] ++ branch bo bi lk)
  | 528 =>
    if bo &&& 4 = 0 then none else
    some ([.ldrC x3 slotPC, .ldrC x6 slotCTR] ++ movi x2 (~~~3) ++ [lsl0 .and x6 x6 x2] ++ branch bo bi lk)
  | 150 => some advance
  | 50 => some rfiCode
  | xo => do
    let op ← crOp xo
    let cd := fld w 6 10
    let one := movi x12 1
    pure ([.ldrC x9 slotCR,
      .log .orr (.reg x5) .zr (.reg x9) .lsr (Fin.ofNat 32 (31 - fld w 11 15))] ++ one ++ [lsl0 .and x5 x5 x12,
      .log .orr (.reg x6) .zr (.reg x9) .lsr (Fin.ofNat 32 (31 - fld w 16 20)), lsl0 .and x6 x6 x12] ++
      op ++ [.subsImm .zr x7 0 false] ++ movi x10 ((1 : W) <<< (31 - cd)) ++
      [lsl0 .orr x11 x9 x10, lsl0 .bic x12 x9 x10, .csel .csel (.reg x11) (.reg x11) (.reg x12) .ne,
       .strC (.reg x11) slotCR] ++ advance)

/-- Opcode 31 X-form logical instructions writing rA. Value in x0, carry setup included. -/
def tr31logical (w : W) (xo : Nat) : Option (List Instr) :=
  let s := [ldg x4 (rD w)]
  let b := [ldg x2 (rB w)]
  let fin := fun (body : List Instr) => some (body ++ [stg (rA w) x0] ++ rec0 w x0 ++ advance)
  match xo with
  | 28 => fin (s ++ b ++ [lsl0 .and x0 x4 x2])
  | 60 => fin (s ++ b ++ [lsl0 .bic x0 x4 x2])
  | 124 => fin (s ++ b ++ [lsl0 .orr x0 x4 x2, notR x0 x0])
  | 284 => fin (s ++ b ++ [lsl0 .eor x0 x4 x2, notR x0 x0])
  | 316 => fin (s ++ b ++ [lsl0 .eor x0 x4 x2])
  | 412 => fin (s ++ b ++ [lsl0 .orn x0 x4 x2])
  | 444 => fin (s ++ b ++ [lsl0 .orr x0 x4 x2])
  | 476 => fin (s ++ b ++ [lsl0 .and x0 x4 x2, notR x0 x0])
  | 26 => fin (s ++ [.clz (.reg x0) (.reg x4)])
  | 922 => fin (s ++ [.log .orr (.reg x0) .zr (.reg x4) .lsl 16, .log .orr (.reg x0) .zr (.reg x0) .asr 16])
  | 954 => fin (s ++ [.log .orr (.reg x0) .zr (.reg x4) .lsl 24, .log .orr (.reg x0) .zr (.reg x0) .asr 24])
  | 24 => fin (s ++ b ++ [.shiftv .lsl (.reg x0) (.reg x4) (.reg x2)] ++ movi x5 ((1 : W) <<< 5) ++
      [.log .ands .zr (.reg x2) (.reg x5) .lsl 0, .csel .csel (.reg x0) .zr (.reg x0) .ne])
  | 536 => fin (s ++ b ++ [.shiftv .lsr (.reg x0) (.reg x4) (.reg x2)] ++ movi x5 ((1 : W) <<< 5) ++
      [.log .ands .zr (.reg x2) (.reg x5) .lsl 0, .csel .csel (.reg x0) .zr (.reg x0) .ne])
  | 792 =>
    some (s ++ b ++ movi x5 63 ++ [lsl0 .and x3 x2 x5, .subsImm .zr x3 32 false] ++ movi x5 31 ++
      [.csel .csel (.reg x5) (.reg x5) (.reg x3) .hs, .shiftv .asr (.reg x0) (.reg x4) (.reg x5)] ++
      movi x6 1 ++ [.shiftv .lsl (.reg x6) (.reg x6) (.reg x3), .subImm x6 x6 1 false] ++ movi x7 0xFFFFFFFF ++
      [.csel .csel (.reg x6) (.reg x7) (.reg x6) .hs,
       .log .ands .zr (.reg x4) (.reg x6) .lsl 0, .log .orr (.reg x7) .zr (.reg x4) .lsr 31,
       .csel .csel (.reg x6) (.reg x7) .zr .ne, stg (rA w) x0] ++ setCa ++ rec0 w x0 ++ advance)
  | 824 =>
    let n := fld w 16 20
    some (s ++ movi x5 (BitVec.ofNat 32 n) ++ [.shiftv .asr (.reg x0) (.reg x4) (.reg x5)] ++
      movi x6 (BitVec.ofNat 32 (2 ^ n - 1)) ++
      [.log .ands .zr (.reg x4) (.reg x6) .lsl 0, .log .orr (.reg x7) .zr (.reg x4) .lsr 31,
       .csel .csel (.reg x6) (.reg x7) .zr .ne, stg (rA w) x0] ++ setCa ++ rec0 w x0 ++ advance)
  | _ => none

/-- The carry flag := XER[CA]. Clobbers x3, x5. -/
def caIn : List Instr :=
  [.ldrC x3 slotXER, .log .orr (.reg x5) .zr (.reg x3) .lsl 2, .addReg true .zr (.reg x5) (.reg x5) .lsl 0]

/-- Opcode 31 XO-form arithmetic with OE = 0, writing rD from x1 = rA, x2 = rB. -/
def tr31arith (w : W) (xo : Nat) : Option (List Instr) :=
  let ab := [ldg x1 (rA w), ldg x2 (rB w)]
  let fin := fun (body : List Instr) => some (ab ++ body ++ [stg (rD w) x0] ++ rec0 w x0 ++ advance)
  let finC := fun (body : List Instr) =>
    some (ab ++ body ++ [stg (rD w) x0] ++ carryToX6 ++ setCa ++ rec0 w x0 ++ advance)
  match xo with
  | 10 => finC [.addReg true (.reg x0) (.reg x1) (.reg x2) .lsl 0]
  | 8 => finC [.subReg true (.reg x0) (.reg x2) (.reg x1) .lsl 0]
  | 138 => finC (caIn ++ [.adc true (.reg x0) (.reg x1) (.reg x2)])
  | 136 => finC (caIn ++ [.sbc true (.reg x0) (.reg x2) (.reg x1)])
  | 202 => finC (caIn ++ [.adc true (.reg x0) (.reg x1) .zr])
  | 200 => finC (caIn ++ [.sbc true (.reg x0) .zr (.reg x1)])
  | 234 => finC (caIn ++ movi x7 (BitVec.allOnes 32) ++ [.adc true (.reg x0) (.reg x1) (.reg x7)])
  | 232 => finC (caIn ++ movi x7 (BitVec.allOnes 32) ++ [.sbc true (.reg x0) (.reg x7) (.reg x1)])
  | 266 => fin [.addReg false (.reg x0) (.reg x1) (.reg x2) .lsl 0]
  | 40 => fin [.subReg false (.reg x0) (.reg x2) (.reg x1) .lsl 0]
  | 104 => fin [.subReg false (.reg x0) .zr (.reg x1) .lsl 0]
  | 235 => fin [.madd (.reg x0) (.reg x1) (.reg x2) .zr]
  | 75 => fin [.smull x0 (.reg x1) (.reg x2), .lsr64 x0 x0 32]
  | 11 => fin [.umull x0 (.reg x1) (.reg x2), .lsr64 x0 x0 32]
  | 459 => fin [.udiv (.reg x0) (.reg x1) (.reg x2)]
  | 491 => fin ([.sdiv (.reg x0) (.reg x1) (.reg x2)] ++ movi x5 31 ++
      [.shiftv .asr (.reg x5) (.reg x1) (.reg x5), .subsImm .zr x2 0 false,
       .csel .csel (.reg x0) (.reg x5) (.reg x0) .eq] ++
      movi x6 0x80000000 ++ movi x7 (BitVec.allOnes 32) ++
      [lsl0 .eor x8 x1 x6, lsl0 .eor x9 x2 x7, lsl0 .orr x8 x8 x9, .subsImm .zr x8 0 false,
       .csel .csel (.reg x0) (.reg x5) (.reg x0) .eq])
  | _ => none

/-- SPR slot for mfspr/mtspr. -/
def sprSlot (spr : Nat) : Fin 2048 :=
  match spr with
  | 1 => slotXER
  | 8 => slotLR
  | 9 => slotCTR
  | k => Fin.ofNat 2048 (1024 + k)

/-- The guest needs its environment: status 3, PC unchanged. -/
def needEnv : List Instr := [.movz x3 3 false, .strC (.reg x3) slotStatus]
/-- An invalid instruction: status 2, PC kept. -/
def faultCode : List Instr := [.movz x3 2 false, .strC (.reg x3) slotStatus]

/-- The CR mask that `mtcrf` writes for field mask `crm`. -/
def crfMask (crm : Nat) : W := (List.range 8).foldl (fun m f =>
  if crm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0

/-- Context slot of segment register `i`. -/
def srSlot (i : Nat) : Fin 2048 := Fin.ofNat 2048 (40 + i % 16)

def tr31 (w : W) : Option (List Instr) :=
  let xo := fld w 21 30
  match tr31arith w xo with
  | some c => some c
  | none =>
  match tr31logical w xo with
  | some c => some c
  | none =>
  match xo with
  | 0 => if fld w 10 10 = 1 then none else
      some ([ldg x1 (rA w), ldg x2 (rB w)] ++ crCompare (fld w 6 8) true x1 (.reg x2) ++ advance)
  | 32 => if fld w 10 10 = 1 then none else
      some ([ldg x1 (rA w), ldg x2 (rB w)] ++ crCompare (fld w 6 8) false x1 (.reg x2) ++ advance)
  | 19 => some ([.ldrC x0 slotCR, stg (rD w) x0] ++ advance)
  | 339 =>
    let spr := fld w 16 20 * 32 + fld w 11 15
    if spr = 22 ∨ spr = 268 ∨ spr = 269 then some needEnv
    else some ([.ldrC x0 (sprSlot spr), stg (rD w) x0] ++ advance)
  | 467 =>
    let spr := fld w 16 20 * 32 + fld w 11 15
    if spr = 22 ∨ spr = 284 ∨ spr = 285 ∨ spr = 923 then some needEnv
    else some ([ldg x0 (rD w), .strC (.reg x0) (sprSlot spr)] ++ advance)
  | 4 | 371 => some needEnv
  | 83 => some ([.ldrC x0 slotMSR, stg (rD w) x0] ++ advance)
  | 144 => some ([.ldrC x9 slotCR, ldg x4 (rD w)] ++ movi x10 (crfMask (fld w 12 19)) ++
      [lsl0 .bic x9 x9 x10, lsl0 .and x4 x4 x10, lsl0 .orr x9 x9 x4, .strC (.reg x9) slotCR] ++ advance)
  | 146 => some ([ldg x0 (rD w), .strC (.reg x0) slotMSR] ++ advance)
  | 210 => some ([ldg x0 (rD w), .strC (.reg x0) (srSlot (fld w 12 15))] ++ advance)
  | 595 => some ([.ldrC x0 (srSlot (fld w 12 15)), stg (rD w) x0] ++ advance)
  | 54 | 86 | 246 | 278 | 306 | 470 | 566 | 982 | 598 | 854 => some advance
  | _ => none

/-! ## Floating point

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

/-- d0 := d0 rounded to single precision. -/
def roundS0 : List Instr := [.fcvtSD 0 0, .fcvtDS 0 0]
/-- d0 := -d0 unless d0 is a NaN. Clobbers d1. -/
def negNum0 : List Instr := [.fop1 .neg 1 0, .fcmp 0 0, .fcsel 0 0 1 .vs]
/-- d `d` := 1.0. Clobbers x0. -/
def oneD (d : FReg) : List Instr := [.movz64 x0 0x3FF0 3, .fmovDX d (.reg x0)]

/-- Replace CR field `f` with FL, FG, FE, FU from the flags of a preceding `fcmp`.
Clobbers x5-x12. -/
def fpccTail (f : Nat) : List Instr :=
  let sh := 28 - 4 * f
  movi x5 8 ++ [.csel .csel (.reg x6) (.reg x5) .zr .mi] ++
  movi x5 4 ++ [.csel .csel (.reg x7) (.reg x5) .zr .gt] ++
  movi x5 2 ++ [.csel .csel (.reg x8) (.reg x5) .zr .eq] ++
  movi x5 1 ++ [.csel .csel (.reg x10) (.reg x5) .zr .vs,
    lsl0 .orr x6 x6 x7, lsl0 .orr x6 x6 x8, lsl0 .orr x6 x6 x10,
    .ldrC x11 slotCR] ++
  movi x12 (~~~((0xF : W) <<< sh)) ++ [lsl0 .and x11 x11 x12] ++
  movi x12 0xF ++ [lsl0 .and x6 x6 x12,
    .log .orr (.reg x11) (.reg x11) (.reg x6) .lsl (Fin.ofNat 32 sh),
    .strC (.reg x11) slotCR]

/-- `fcmpu`/`fcmpo` of FPRs `a` and `b` into CR field `f`. -/
def fpCompare (f : Nat) (a b : Fin 32) : List Instr :=
  [ldF 0 a, ldF 1 b, .fcmp 0 1] ++ fpccTail f

/-- A-form arithmetic of opcodes 59 (`single`) and 63 into d0, record bit clear. -/
def fpArith (w : W) (single : Bool) : Option (List Instr) :=
  let a := ldF 0 (rA w)
  let b := ldF 1 (rB w)
  let c := ldF 2 (rC w)
  let post := if single then roundS0 else []
  let core : Option (List Instr) :=
    match fld w 26 30 with
    | 18 => some ([a, b, .fop2 .div true 0 0 1] ++ post)
    | 20 => some ([a, b, .fop2 .sub true 0 0 1] ++ post)
    | 21 => some ([a, b, .fop2 .add true 0 0 1] ++ post)
    | 25 => some ([a, c, .fop2 .mul true 0 0 2] ++ post)
    | 28 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ post)
    | 29 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ post)
    | 30 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ post ++ negNum0)
    | 31 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ post ++ negNum0)
    | 23 => if single then none else some [a, b, c, .fcmpZ 0, .fcsel 0 2 1 .ge]
    | 26 => if single then none else some ([b, .fop1 .sqrt 1 1] ++ oneD 0 ++ [.fop2 .div true 0 0 1])
    | 24 => if single then some (oneD 0 ++ [b, .fop2 .div true 0 0 1] ++ roundS0) else none
    | _ => none
  if fld w 31 31 = 1 then none else
  core.map fun c => c ++ [stF (rD w) 0] ++ (if single then [stF1 (rD w) 0] else []) ++ advance

/-! ## Paired singles (opcode 4) -/

/-- Load slot 0 (`one` false) or slot 1 of guest FPR `i` into `d`. -/
def ldS (d : FReg) (i : Fin 32) (one : Bool) : Instr := if one then .fldrC d (ps1K i) else ldF d i

/-- One slot of a paired-single A-form: operands loaded by `a` into d0, `b` into d1,
`c` into d2; result in d0, rounded to single precision except for `ps_sel`. -/
def psCore (k : Nat) (a b c : Instr) : Option (List Instr) :=
  match k with
  | 18 => some ([a, b, .fop2 .div true 0 0 1] ++ roundS0)
  | 20 => some ([a, b, .fop2 .sub true 0 0 1] ++ roundS0)
  | 21 => some ([a, b, .fop2 .add true 0 0 1] ++ roundS0)
  | 25 => some ([a, c, .fop2 .mul true 0 0 2] ++ roundS0)
  | 28 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ roundS0)
  | 29 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ roundS0)
  | 30 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ roundS0 ++ negNum0)
  | 31 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ roundS0 ++ negNum0)
  | 23 => some [a, b, c, .fcmpZ 0, .fcsel 0 2 1 .ge]
  | 26 => some ([b, .fop1 .sqrt 1 1] ++ oneD 0 ++ [.fop2 .div true 0 0 1] ++ roundS0)
  | 24 => some (oneD 0 ++ [b, .fop2 .div true 0 0 1] ++ roundS0)
  | _ => none

/-- Slot 0 into d4, slot 1 into d0, then both into rD. -/
def psBoth (w : W) (s0 s1 : List Instr) : List Instr :=
  s0 ++ [.fop1 .mov 4 0] ++ s1 ++ [stF (rD w) 4, stF1 (rD w) 0] ++ advance

def psSlot (w : W) (k : Nat) (sa sb sc : Bool) : Option (List Instr) :=
  psCore k (ldS 0 (rA w) sa) (ldS 1 (rB w) sb) (ldS 2 (rC w) sc)

def paired (w : W) : Option (List Instr) :=
  if fld w 31 31 = 1 then none else
  let a := rA w
  let b := rB w
  let c := rC w
  let both := fun (s0 s1 : Option (List Instr)) => do
    let x ← s0
    let y ← s1
    pure (psBoth w x y)
  match fld w 26 30 with
  | 10 => both (psSlot w 21 false true false) (some ([ldS 0 c true] ++ roundS0))
  | 11 => both (some ([ldS 0 c false] ++ roundS0)) (psSlot w 21 false true false)
  | 12 => both (psSlot w 25 false false false) (psSlot w 25 true false false)
  | 13 => both (psSlot w 25 false false true) (psSlot w 25 true false true)
  | 14 => both (psSlot w 29 false false false) (psSlot w 29 true true false)
  | 15 => both (psSlot w 29 false false true) (psSlot w 29 true true true)
  | 18 | 20 | 21 | 23 | 24 | 25 | 26 | 28 | 29 | 30 | 31 =>
    both (psSlot w (fld w 26 30) false false false) (psSlot w (fld w 26 30) true true true)
  | _ =>
  match fld w 21 30 with
  | 0 | 32 => some (fpCompare (fld w 6 8) a b ++ advance)
  | 40 => some (psBoth w [ldS 0 b false, .fop1 .neg 0 0] [ldS 0 b true, .fop1 .neg 0 0])
  | 72 => some (psBoth w [ldS 0 b false] [ldS 0 b true])
  | 264 => some (psBoth w [ldS 0 b false, .fop1 .abs 0 0] [ldS 0 b true, .fop1 .abs 0 0])
  | 528 => some (psBoth w [ldS 0 a false] [ldS 0 b false])
  | 560 => some (psBoth w [ldS 0 a false] [ldS 0 b true])
  | 592 => some (psBoth w [ldS 0 a true] [ldS 0 b false])
  | 624 => some (psBoth w [ldS 0 a true] [ldS 0 b true])
  | 1014 => some needEnv
  | _ => none

/-- `fctiw` (`zero` false) and `fctiwz`: integer in the low word, 0xFFF80000 or
0xFFF80001 in the high word. -/
def ctiwCode (w : W) (zero : Bool) : List Instr :=
  [ldF 1 (rB w), if zero then .fcvtzs (.reg x0) 1 true else .fcvtns (.reg x0) 1, .fcmp 1 1] ++
  movi x2 0x80000000 ++ [.csel .csel (.reg x0) (.reg x2) (.reg x0) .vs,
    .fmovXD x3 1, .log64 .orr (.reg x3) .zr (.reg x3) .lsr 63, .subsImm .zr x0 0 false,
    .csel .csel (.reg x3) (.reg x3) .zr .eq] ++ movi x4 0xFFF80000 ++
  [lsl0 .orr x4 x4 x3, .log64 .orr (.reg x0) (.reg x0) (.reg x4) .lsl 32, .fmovDX 0 (.reg x0),
   stF (rD w) 0]

def fp63 (w : W) : Option (List Instr) :=
  match fpArith w false with
  | some c => some c
  | none =>
  if fld w 31 31 = 1 then none else
  let fin := fun (c : List Instr) => some (c ++ advance)
  match fld w 21 30 with
  | 0 | 32 => fin (fpCompare (fld w 6 8) (rA w) (rB w))
  | 12 => fin ([ldF 0 (rB w)] ++ roundS0 ++ [stF (rD w) 0, stF1 (rD w) 0])
  | 14 => fin (ctiwCode w false)
  | 15 => fin (ctiwCode w true)
  | 40 => fin [ldF 1 (rB w), .fop1 .neg 0 1, stF (rD w) 0]
  | 72 => fin [ldF 1 (rB w), stF (rD w) 1]
  | 136 => fin [ldF 1 (rB w), .fop1 .abs 0 1, .fop1 .neg 0 0, stF (rD w) 0]
  | 264 => fin [ldF 1 (rB w), .fop1 .abs 0 1, stF (rD w) 0]
  | 38 => fin ([.ldrC x0 slotFPSCR] ++ movi x1 ((1 : W) <<< (31 - fld w 6 10)) ++
      [lsl0 .orr x0 x0 x1, .strC (.reg x0) slotFPSCR])
  | 70 => fin ([.ldrC x0 slotFPSCR] ++ movi x1 ((1 : W) <<< (31 - fld w 6 10)) ++
      [lsl0 .bic x0 x0 x1, .strC (.reg x0) slotFPSCR])
  | 134 =>
    let sh := 28 - 4 * fld w 6 8
    fin ([.ldrC x0 slotFPSCR] ++ movi x1 (~~~((0xF : W) <<< sh)) ++ [lsl0 .and x0 x0 x1] ++
      movi x1 ((BitVec.ofNat 32 (fld w 16 19) &&& 0xF) <<< sh) ++ [lsl0 .orr x0 x0 x1, .strC (.reg x0) slotFPSCR])
  | 711 =>
    let fm := fld w 7 14
    let m : W := (List.range 8).foldl (fun m f =>
      if fm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0
    fin ([.ldrC x0 slotFPSCR, .ldrC x2 (ps0Lo (rB w))] ++ movi x1 m ++
      [lsl0 .bic x0 x0 x1, lsl0 .and x2 x2 x1, lsl0 .orr x0 x0 x2, .strC (.reg x0) slotFPSCR])
  | 583 => fin ([.ldrC x0 slotFPSCR] ++ movi x1 0xFFF80000 ++
      [.log64 .orr (.reg x0) (.reg x0) (.reg x1) .lsl 32, .fmovDX 0 (.reg x0), stF (rD w) 0])
  | _ => none

def fp59 (w : W) : Option (List Instr) := fpArith w true

/-- Straight-line code for an instruction that does not access guest memory. -/
def plainOp (w : W) : Option (List Instr) :=
  let d := rD w
  let a := rA w
  let si := Ppc.simm w
  let ui := Ppc.uimm w
  match fld w 0 5 with
  | 0 => some faultCode
  | 3 => some needEnv
  | 4 => paired w
  | 59 => fp59 w
  | 63 => fp63 w
  | 7 => some ([ldg x1 a] ++ movi x2 si ++ [.madd (.reg x0) (.reg x1) (.reg x2) .zr, stg d x0] ++ advance)
  | 8 => some ([ldg x1 a] ++ movi x2 si ++ [.subReg true (.reg x0) (.reg x2) (.reg x1) .lsl 0, stg d x0] ++
      carryToX6 ++ setCa ++ advance)
  | 10 => if fld w 10 10 = 1 then none else
      some ([ldg x1 a] ++ movi x2 ui ++ crCompare (fld w 6 8) false x1 (.reg x2) ++ advance)
  | 11 => if fld w 10 10 = 1 then none else
      some ([ldg x1 a] ++ movi x2 si ++ crCompare (fld w 6 8) true x1 (.reg x2) ++ advance)
  | 12 => some ([ldg x1 a] ++ movi x2 si ++ [.addReg true (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++
      carryToX6 ++ setCa ++ advance)
  | 13 => some ([ldg x1 a] ++ movi x2 si ++ [.addReg true (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++
      carryToX6 ++ setCa ++ crCompare 0 true x0 .zr ++ advance)
  | 14 => some (ldA0 x1 w ++ movi x2 si ++ [.addReg false (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++ advance)
  | 15 => some (ldA0 x1 w ++ movi x2 (si <<< 16) ++ [.addReg false (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++ advance)
  | 16 =>
    let bd : W := (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32
    some ([.ldrC x3 slotPC] ++ movi x2 bd ++
      [if fld w 30 30 = 1 then lsl0 .orr x6 x2 x2 else .addReg false (.reg x6) (.reg x3) (.reg x2) .lsl 0] ++
      branch (fld w 6 10) (fld w 11 15) (fld w 31 31 = 1))
  | 17 => some (advance ++ [.movz x0 1 false, .strC (.reg x0) slotStatus])
  | 18 =>
    let li : W := (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32
    some ([.ldrC x3 slotPC] ++ movi x2 li ++
      [if fld w 30 30 = 1 then lsl0 .orr x6 x2 x2 else .addReg false (.reg x6) (.reg x3) (.reg x2) .lsl 0] ++
      (if fld w 31 31 = 1 then [.addImm x7 x3 4 false, .strC (.reg x7) slotLR] else []) ++
      [.strC (.reg x6) slotPC])
  | 19 => tr19 w
  | 20 =>
    let m := Ppc.mask (fld w 21 25) (fld w 26 30)
    some ([ldg x4 d, ldg x1 a] ++ rotl (fld w 16 20) ++ movi x2 m ++
      [lsl0 .and x0 x0 x2, lsl0 .bic x1 x1 x2, lsl0 .orr x0 x0 x1, stg a x0] ++ rec0 w x0 ++ advance)
  | 21 =>
    some ([ldg x4 d] ++ rotl (fld w 16 20) ++ movi x2 (Ppc.mask (fld w 21 25) (fld w 26 30)) ++
      [lsl0 .and x0 x0 x2, stg a x0] ++ rec0 w x0 ++ advance)
  | 24 => some ([ldg x4 d] ++ movi x2 ui ++ [lsl0 .orr x0 x4 x2, stg a x0] ++ advance)
  | 25 => some ([ldg x4 d] ++ movi x2 (ui <<< 16) ++ [lsl0 .orr x0 x4 x2, stg a x0] ++ advance)
  | 26 => some ([ldg x4 d] ++ movi x2 ui ++ [lsl0 .eor x0 x4 x2, stg a x0] ++ advance)
  | 27 => some ([ldg x4 d] ++ movi x2 (ui <<< 16) ++ [lsl0 .eor x0 x4 x2, stg a x0] ++ advance)
  | 28 => some ([ldg x4 d] ++ movi x2 ui ++ [lsl0 .and x0 x4 x2, stg a x0] ++ crCompare 0 true x0 .zr ++ advance)
  | 29 => some ([ldg x4 d] ++ movi x2 (ui <<< 16) ++ [lsl0 .and x0 x4 x2, stg a x0] ++
      crCompare 0 true x0 .zr ++ advance)
  | 31 => tr31 w
  | _ => none

/-- The negated condition. -/
def _root_.Spec.Arm.Cond.not : Cond → Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt

/-- Code for one guest instruction. `pre` changes only registers and flags. When
`guard` is `some c` and `c` holds after `pre`, the guest needs its environment and the
block stops; otherwise `body` runs. -/
structure Tr where
  pre : List Instr := []
  guard : Option Cond := none
  body : List Instr

/-- Flags for the address in x1: `hs` holds when it is not in main RAM. Clobbers x2, x5. -/
def ramCheck : List Instr :=
  movi x2 0x80000000 ++ [lsl0 .eor x2 x1 x2] ++ movi x5 0x01800000 ++
  [.subReg true .zr (.reg x2) (.reg x5) .lsl 0]

/-- A guest memory access with its effective address in x1. -/
def memTr (ea : List Instr) (body : List Instr) : Tr :=
  { pre := ea ++ ramCheck, guard := some .hs, body }

def loadOp (ea : List Instr) (w : W) (sz : Nat) (upd : Bool) : Option Tr := do
  let v ← loadVal sz
  pure (memTr ea (v ++ [stg (rD w) x0] ++ (if upd then [stg (rA w) x1] else []) ++ advance))

def storeOp (ea : List Instr) (w : W) (sz : Nat) (upd : Bool) : Option Tr := do
  let v ← storeVal sz
  pure (memTr ea ([ldg x4 (rD w)] ++ v ++ (if upd then [stg (rA w) x1] else []) ++ advance))

/-- `lfs` body: the word at x1, widened as `Fp.loadS`, into d0. Clobbers x0, x2-x6, d1. -/
def lfsVal : List Instr :=
  [.ldrG .w x0 x1, .rev (.reg x0) (.reg x0), .fmovSW 0 (.reg x0), .fcvtDS 0 0,
   .movz64 x2 0x7FF0 3, .movz64 x3 0xE000 1, .movk64 x3 0xFFFF 2, .movk64 x3 0x000F 3,
   .log64 .and (.reg x3) (.reg x3) (.reg x0) .lsl 29, .movz64 x4 0x8000 3,
   .log64 .and (.reg x4) (.reg x4) (.reg x0) .lsl 32,
   .log64 .orr (.reg x2) (.reg x2) (.reg x3) .lsl 0, .log64 .orr (.reg x2) (.reg x2) (.reg x4) .lsl 0,
   .fmovDX 1 (.reg x2)] ++ movi x6 0x7FFFFFFF ++ [lsl0 .and x5 x0 x6] ++ movi x6 0x7F800000 ++
  [.subReg true .zr (.reg x5) (.reg x6) .lsl 0, .fcsel 0 1 0 .hi]

/-- `stfs` value: d0 as `Fp.storeS`, into x4. Clobbers x0, x5-x8, d1. -/
def stfsVal : List Instr :=
  [.fmovXD x0 0, .fcvtSD 1 0, .fmovWS x4 1, .log64 .orr (.reg x5) .zr (.reg x0) .lsr 32] ++
  movi x6 0xC0000000 ++ [lsl0 .and x5 x5 x6, .log64 .orr (.reg x7) .zr (.reg x0) .lsr 29] ++
  movi x6 0x3FFFFFFF ++ [lsl0 .and x7 x7 x6, lsl0 .orr x5 x5 x7,
   .log64 .orr (.reg x7) .zr (.reg x0) .lsr 52] ++ movi x6 0x7FF ++ [lsl0 .and x7 x7 x6] ++
  movi x6 896 ++ [.subReg true .zr (.reg x7) (.reg x6) .lsl 0, .csel .csel (.reg x4) (.reg x5) (.reg x4) .hi,
   .log64 .orr (.reg x8) .zr (.reg x0) .lsl 1, .log64 .ands .zr (.reg x8) (.reg x8) .lsl 0,
   .csel .csel (.reg x4) (.reg x5) (.reg x4) .eq]

/-- Body of a floating-point load or store, `kind` as in `Spec.Ppc.fpMem`, with the
address in x1. -/
def fpBody (w : W) (kind : Nat) (upd : Bool) : Option (List Instr) :=
  let d := rD w
  let tail := (if upd then [stg (rA w) x1] else []) ++ advance
  match kind with
  | 0 => some (lfsVal ++ [stF d 0, stF1 d 0] ++ tail)
  | 1 => some ([.ldrG64 x0 x1, .rev64 x0 x0, .fmovDX 0 (.reg x0), stF d 0] ++ tail)
  | 2 => some ([ldF 0 d] ++ stfsVal ++ [.rev (.reg x4) (.reg x4), .strG .w (.reg x4) x1] ++ tail)
  | 3 => some ([ldF 0 d, .fmovXD x4 0, .rev64 x4 x4, .strG64 (.reg x4) x1] ++ tail)
  | 4 => some ([ldF 0 d, .fmovWS x4 0, .rev (.reg x4) (.reg x4), .strG .w (.reg x4) x1] ++ tail)
  | _ => none

def fpMemOp (ea : List Instr) (w : W) (kind : Nat) (upd : Bool) : Option Tr :=
  (fpBody w kind upd).map (memTr ea)

/-! ## Paired-single loads and stores

The GQR is read at run time. `pre` leaves the quantization type in x9 and sets the
`hs` guard when the address is outside RAM or the type is undefined (1-3). -/

/-- `psq_l`/`psq_st` effective address (12-bit displacement) into x1. -/
def eaQ (w : W) (upd : Bool) : List Instr :=
  (if upd then [ldg x1 (rA w)] else ldA0 x1 w) ++ movi x2 ((w.extractLsb' 0 12).signExtend 32) ++
  [.addReg false (.reg x1) (.reg x1) (.reg x2) .lsl 0]

/-- `hs` when x1 is outside RAM or x8 is nonzero (x8 is 0 or 0x80000000). -/
def psqGuard : List Instr :=
  movi x2 0x80000000 ++ [lsl0 .eor x2 x1 x2, lsl0 .orr x2 x2 x8] ++ movi x5 0x01800000 ++
  [.subReg true .zr (.reg x2) (.reg x5) .lsl 0]

/-- x7 := GQR `i`; x9 := the load (bits 16-18) or store (bits 0-2) type; then the guard. -/
def psqAddr (w : W) (load : Bool) : List Instr :=
  eaQ w (fld w 0 5 % 2 = 1) ++ [.ldrC x7 (sprK (912 + fld w 17 19))] ++
  (if load then [.log .orr (.reg x9) .zr (.reg x7) .lsr 16] else [lsl0 .orr x9 x7 x7]) ++
  movi x6 7 ++ [lsl0 .and x9 x9 x6, .subImm x6 x9 1 false, .subsImm .zr x6 3 false] ++
  movi x8 0x80000000 ++ [.csel .csel (.reg x8) (.reg x8) .zr .lo]

def psqPre (w : W) (load : Bool) : List Instr := psqAddr w load ++ psqGuard

/-- From the type in x9 and GQR in x7: x10 := shift (24 or 16), x12 := 2, x13 := element
size, x11 := `2^-scale` (load) or `2^scale` (store) as binary32 bits, x14/x15 := clamp
bounds. -/
def psqSetup (load : Bool) : List Instr :=
  movi x6 1 ++ [.log .ands .zr (.reg x9) (.reg x6) .lsl 0] ++ movi x10 24 ++ movi x6 16 ++
  [.csel .csel (.reg x10) (.reg x6) (.reg x10) .ne] ++ movi x13 1 ++ movi x6 2 ++
  [.csel .csel (.reg x13) (.reg x6) (.reg x13) .ne] ++ movi x15 255 ++ movi x6 65535 ++
  [.csel .csel (.reg x15) (.reg x6) (.reg x15) .ne, .subsImm .zr x9 0 false] ++ movi x6 4 ++
  [.csel .csel (.reg x13) (.reg x6) (.reg x13) .eq] ++ movi x12 2 ++
  [.log .ands .zr (.reg x9) (.reg x12) .lsl 0, .log .orr (.reg x6) .zr (.reg x15) .lsr 1,
   .csel .csel (.reg x15) (.reg x6) (.reg x15) .ne, .log .orn (.reg x6) .zr (.reg x15) .lsl 0] ++ movi x14 0 ++
  [.csel .csel (.reg x14) (.reg x6) (.reg x14) .ne,
   .log .orr (.reg x11) .zr (.reg x7) .lsr (if load then 24 else 8)] ++ movi x6 63 ++
  [lsl0 .and x11 x11 x6, .log .orr (.reg x11) .zr (.reg x11) .lsl 26,
   .log .orr (.reg x11) .zr (.reg x11) .asr 26] ++ movi x6 127 ++
  [if load then .subReg false (.reg x11) (.reg x6) (.reg x11) .lsl 0
   else .addReg false (.reg x11) (.reg x6) (.reg x11) .lsl 0,
   .log .orr (.reg x11) .zr (.reg x11) .lsl 23]

/-- d0 := the element at x1, by the type in x9. Clobbers x0, x2-x6, d1, d2. -/
def qget : List Instr :=
  lfsVal ++
  [.ldrG .w x3 x1, .rev (.reg x3) (.reg x3), .shiftv .lsr (.reg x4) (.reg x3) (.reg x10),
   .shiftv .asr (.reg x3) (.reg x3) (.reg x10), .log .ands .zr (.reg x9) (.reg x12) .lsl 0,
   .csel .csel (.reg x3) (.reg x3) (.reg x4) .ne, .scvtf 1 (.reg x3) false, .fmovSW 2 (.reg x11),
   .fop2 .mul false 1 1 2, .fcvtDS 1 1, .subsImm .zr x9 0 false, .fcsel 0 0 1 .eq]

/-- Store d0 as an element at x1, by the type in x9. Clobbers x0, x2-x8, d1, d2. -/
def qput : List Instr :=
  stfsVal ++
  [.fcvtSD 1 0, .fmovSW 2 (.reg x11), .fop2 .mul false 1 1 2, .fcvtzs (.reg x3) 1 false,
   .subReg true .zr (.reg x3) (.reg x15) .lsl 0, .csel .csel (.reg x3) (.reg x15) (.reg x3) .gt,
   .subReg true .zr (.reg x3) (.reg x14) .lsl 0, .csel .csel (.reg x3) (.reg x14) (.reg x3) .lt,
   .ldrG .w x5 x1, .rev (.reg x5) (.reg x5), .shiftv .lsl (.reg x3) (.reg x3) (.reg x10)] ++ movi x6 1 ++
  [.shiftv .lsl (.reg x6) (.reg x6) (.reg x10), .subImm x6 x6 1 false, lsl0 .and x5 x5 x6,
   lsl0 .orr x3 x3 x5, .subsImm .zr x9 0 false, .csel .csel (.reg x4) (.reg x4) (.reg x3) .eq,
   .rev (.reg x4) (.reg x4), .strG .w (.reg x4) x1]

def psqTail (w : W) : List Instr :=
  (if fld w 0 5 % 2 = 1 then [stg (rA w) x1] else []) ++ advance

def psqLoadBody (w : W) : List Instr :=
  psqSetup true ++ qget ++ [.fop1 .mov 3 0] ++
  (if fld w 16 16 = 1 then oneD 0
   else [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] ++ qget ++
     [.subReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0]) ++
  [stF (rD w) 3, stF1 (rD w) 0] ++ psqTail w

def psqStoreBody (w : W) : List Instr :=
  psqSetup false ++ [ldF 0 (rD w)] ++ qput ++
  (if fld w 16 16 = 1 then []
   else [.fldrC 0 (ps1K (rD w)), .addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] ++ qput ++
     [.subReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0]) ++
  psqTail w

def psqOp (w : W) : Tr :=
  let load := fld w 0 5 ≤ 57
  { pre := psqPre w load, guard := some .hs, body := if load then psqLoadBody w else psqStoreBody w }

/-- `lmw` and `stmw` for register `d + k`, with the address in x1. -/
def lmwStep (d k : Nat) : List Instr :=
  [.addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false, .ldrG .w x0 x2, .rev (.reg x0) (.reg x0),
   stg (Ppc.reg (d + k)) x0]
def stmwStep (d k : Nat) : List Instr :=
  [ldg x0 (Ppc.reg (d + k)), .rev (.reg x0) (.reg x0), .addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false,
   .strG .w (.reg x0) x2]
def multiple (step : Nat → Nat → List Instr) (w : W) : List Instr :=
  (List.range (32 - fld w 6 10)).flatMap (step (fld w 6 10))

/-- `dcbz`: the 32-byte line holding rA|0 + rB, cleared with eight word stores. -/
def eaLine (w : W) : List Instr := eaX w false ++ movi x2 (~~~31) ++ [lsl0 .and x1 x1 x2]
def zeroLine : List Instr :=
  (List.range 8).flatMap fun k => [.addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false, .strG .w .zr x2]

/-- Instructions that access guest memory. -/
def memOp (w : W) : Option Tr :=
  match fld w 0 5 with
  | 31 =>
    match fld w 21 30 with
    | 23 => loadOp (eaX w false) w 4 false
    | 55 => loadOp (eaX w true) w 4 true
    | 87 => loadOp (eaX w false) w 1 false
    | 119 => loadOp (eaX w true) w 1 true
    | 151 => storeOp (eaX w false) w 4 false
    | 183 => storeOp (eaX w true) w 4 true
    | 215 => storeOp (eaX w false) w 1 false
    | 247 => storeOp (eaX w true) w 1 true
    | 279 => loadOp (eaX w false) w 2 false
    | 311 => loadOp (eaX w true) w 2 true
    | 343 => loadOp (eaX w false) w 3 false
    | 375 => loadOp (eaX w true) w 3 true
    | 407 => storeOp (eaX w false) w 2 false
    | 439 => storeOp (eaX w true) w 2 true
    | 790 => loadOp (eaX w false) w 5 false
    | 534 => loadOp (eaX w false) w 6 false
    | 918 => storeOp (eaX w false) w 5 false
    | 662 => storeOp (eaX w false) w 6 false
    | 535 => fpMemOp (eaX w false) w 0 false
    | 567 => fpMemOp (eaX w true) w 0 true
    | 599 => fpMemOp (eaX w false) w 1 false
    | 631 => fpMemOp (eaX w true) w 1 true
    | 663 => fpMemOp (eaX w false) w 2 false
    | 695 => fpMemOp (eaX w true) w 2 true
    | 727 => fpMemOp (eaX w false) w 3 false
    | 759 => fpMemOp (eaX w true) w 3 true
    | 983 => fpMemOp (eaX w false) w 4 false
    | 1014 => some (memTr (eaLine w) (zeroLine ++ advance))
    | _ => none
  | 32 => loadOp (eaD w false) w 4 false
  | 33 => loadOp (eaD w true) w 4 true
  | 34 => loadOp (eaD w false) w 1 false
  | 35 => loadOp (eaD w true) w 1 true
  | 36 => storeOp (eaD w false) w 4 false
  | 37 => storeOp (eaD w true) w 4 true
  | 38 => storeOp (eaD w false) w 1 false
  | 39 => storeOp (eaD w true) w 1 true
  | 40 => loadOp (eaD w false) w 2 false
  | 41 => loadOp (eaD w true) w 2 true
  | 42 => loadOp (eaD w false) w 3 false
  | 43 => loadOp (eaD w true) w 3 true
  | 44 => storeOp (eaD w false) w 2 false
  | 45 => storeOp (eaD w true) w 2 true
  | 46 => some (memTr (eaD w false) (multiple lmwStep w ++ advance))
  | 47 => some (memTr (eaD w false) (multiple stmwStep w ++ advance))
  | 56 | 57 | 60 | 61 => some (psqOp w)
  | 48 => fpMemOp (eaD w false) w 0 false
  | 49 => fpMemOp (eaD w true) w 0 true
  | 50 => fpMemOp (eaD w false) w 1 false
  | 51 => fpMemOp (eaD w true) w 1 true
  | 52 => fpMemOp (eaD w false) w 2 false
  | 53 => fpMemOp (eaD w true) w 2 true
  | 54 => fpMemOp (eaD w false) w 3 false
  | 55 => fpMemOp (eaD w true) w 3 true
  | _ => none

/-- Code for one instruction word. -/
def translate (w : W) : Option Tr :=
  match memOp w with
  | some t => some t
  | none => (plainOp w).map fun body => { body }

/-- Instructions that fall through to the next one. -/
def isData : Instr → Bool
  | .b _ | .bcond _ _ | .cbz _ _ _ | .tbz _ _ _ _ | .jmp _ | .exit => false
  | _ => true

/-- Does `i` store to context slot `k`? -/
def writesSlot (k : Fin 2048) : Instr → Bool
  | .strC _ k' => k' == k
  | .fstrC _ k' => k.val / 2 == k'.val
  | _ => false

/-- Does `i` load context slot `k`? -/
def readsSlot (k : Fin 2048) : Instr → Bool
  | .ldrC _ k' => k' == k
  | .fldrC _ k' => k.val / 2 == k'.val
  | _ => false

/-- Code that does not touch the PC slot or write the status slot. -/
def pcFree (l : List Instr) : Bool :=
  l.all fun i => !writesSlot slotPC i && !writesSlot slotStatus i && !readsSlot slotPC i

/-- Code that ends with `advance` and, before it, does not touch the PC slot or write
the status slot. The next guest instruction can follow in the same block. -/
def chainable (body : List Instr) : Bool :=
  body.drop (body.length - 3) == advance && pcFree (body.take (body.length - 3))

/-- Chainable code without its final `advance`. -/
def preOf (body : List Instr) : List Instr := body.take (body.length - 3)

def chainableTr (t : Tr) : Bool := chainable t.body && pcFree t.pre

/-- The translations of the guest instructions of a block starting at `pc`. All but
the last are chainable. Stops after `fuel` instructions, after code that is not
chainable, or before an address in `stop`. -/
def gather (img : Image) (stop : W → Bool) : Nat → W → Option (List Tr)
  | 0, _ => none
  | n + 1, pc =>
    match img.fetch pc with
    | none => none
    | some w =>
      match translate w with
      | none => none
      | some t =>
        if chainableTr t && !stop (pc + 4) then
          match gather img stop n (pc + 4) with
          | some ts => some (t :: ts)
          | none => some [t]
        else some [t]

/-- One step of block code: an instruction, or a stop when `c` holds that first runs
`stub`. -/
inductive Item where
  | op (i : Instr)
  | exitIf (c : Cond) (stub : List Instr)

/-- Flat code for `items` starting at block index `o`. -/
def compile : Nat → List Item → List Instr
  | _, [] => []
  | o, .op i :: r => i :: compile (o + 1) r
  | o, .exitIf c stub :: r =>
    (.bcond c.not (o + stub.length + 2) :: stub ++ [Instr.exit]) ++ compile (o + stub.length + 2) r

/-- Stop at guest address `pc` because the guest needs its environment. -/
def stub (pc : W) : List Instr :=
  movi x3 pc ++ [Instr.strC (.reg x3) slotPC, .movz x3 3 false, .strC (.reg x3) slotStatus]

/-- Items for the instruction at `pc`. The last instruction of a block first stores
its PC and keeps its full body; the others drop their PC update. -/
def trItems (pc : W) (t : Tr) (last : Bool) : List Item :=
  ((if last then movi x3 pc ++ [Instr.strC (.reg x3) slotPC] else []) ++ t.pre).map .op ++
  (match t.guard with | some c => [.exitIf c (stub pc)] | none => []) ++
  (if last then t.body else preOf t.body).map .op

def blockItems : W → List Tr → List Item
  | _, [] => []
  | pc, [t] => trItems pc t true
  | pc, t :: ts => trItems pc t false ++ blockItems (pc + 4) ts

/-- Every instruction in `items`, stubs included. -/
def itemInstrs : List Item → List Instr
  | [] => []
  | .op i :: r => i :: itemInstrs r
  | .exitIf _ stub :: r => stub ++ itemInstrs r

/-- Code for the guest code at `pc`, without its tail, and the address of its last
guest instruction. -/
def rawAt (img : Image) (stop : W → Bool) (len : Nat) (pc : W) : Option (List Instr × W) :=
  match gather img stop len pc with
  | none => none
  | some ts =>
    let items := blockItems pc ts
    if (itemInstrs items).all isData then
      some (compile 0 items, pc + BitVec.ofNat 32 (4 * (ts.length - 1)))
    else none

/-- Jumps to known blocks. Each guard compares the guest PC in x0 with `t` and jumps
to block `j` on a match. `base` is the index of the first guard in the block. -/
def guards (base : Nat) : List (W × Nat) → List Instr
  | [] => [Instr.exit]
  | (t, j) :: g =>
    movi x1 t ++ [.log .eor (.reg x2) (.reg x0) (.reg x1) .lsl 0, .cbz true x2 (base + 5), .jmp j] ++
      guards (base + 5) g

/-- Block tail at index `L`: exit if the guest stopped, else try the guards. -/
def tail (L : Nat) (g : List (W × Nat)) : List Instr :=
  [.ldrC x0 slotStatus, .cbz false x0 (L + 3), Instr.exit, .ldrC x0 slotPC] ++ guards (L + 4) g

/-- Direct branch targets and the addresses after branches: where guest control
usually enters straight-line code. -/
def leaders (img : Image) (pcs : List W) : List W :=
  pcs.flatMap fun pc =>
    match img.fetch pc with
    | none => []
    | some w =>
      match fld w 0 5 with
      | 16 => [pc + 4, (if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32]
      | 18 => [pc + 4, (if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32]
      | 17 | 19 => [pc + 4]
      | _ => []

/-- Likely guest PCs after the instruction at `pc`: a direct branch target first. -/
def succs (img : Image) (pc : W) : List W :=
  match img.fetch pc with
  | none => []
  | some w =>
    match fld w 0 5 with
    | 16 => [(if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32, pc + 4]
    | 18 => [(if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32]
    | _ => [pc + 4]

/-- Every word address of every text section. -/
def textPCs (img : Image) : List W :=
  img.text.toList.flatMap fun s => (List.range (s.bytes.size / 4)).map fun k => s.addr + BitVec.ofNat 32 (4 * k)

/-- Long blocks start at the entry point and at leaders. Every other address gets a
one-instruction block, so control that arrives there indirectly still has code.
Each item is the entry, the code without its tail, and the last guest address. -/
def rawBlocks (img : Image) : List (W × List Instr × W) :=
  let pcs := textPCs img
  let ls : Std.HashSet Nat := Std.HashSet.ofList ((img.entry :: leaders img pcs).map BitVec.toNat)
  let stop := fun (a : W) => ls.contains a.toNat
  pcs.filterMap fun pc => (rawAt img stop (if stop pc then 64 else 1) pc).map (pc, ·)

/-- Guards for a block whose last guest instruction is at `last`: each likely
successor that has a block, with that block's index. -/
def jumps (img : Image) (es : Array W) (idx : Std.HashMap Nat Nat) (last : W) : List (W × Nat) :=
  (succs img last).filterMap fun t =>
    match idx.get? t.toNat with
    | some j => if es[j]? = some t then some (t, j) else none
    | none => none

def mkBlock (img : Image) (es : Array W) (idx : Std.HashMap Nat Nat) (x : W × List Instr × W) : Block :=
  { entry := x.1, code := (x.2.1 ++ tail x.2.1.length (jumps img es idx x.2.2)).toArray }

/-- Index of the first block for each entry address. -/
def entryIndex (es : Array W) : Std.HashMap Nat Nat :=
  es.foldr (fun e (p : Std.HashMap Nat Nat × Nat) => (p.1.insert e.toNat (p.2 - 1), p.2 - 1)) ({}, es.size) |>.1

def recompile (img : Image) : Program :=
  let raw := rawBlocks img
  let es := (raw.map Prod.fst).toArray
  { blocks := (raw.map (mkBlock img es (entryIndex es))).toArray }

end Impl
