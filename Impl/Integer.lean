import Impl.Context

/-! Integer instructions: compares, carries, rotates, and opcode 31 arithmetic, logic,
and register moves. -/
namespace Impl
open Spec Arm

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

/-- The CR mask that `mtcrf` writes for field mask `crm`. -/
def crfMask (crm : Nat) : W := (List.range 8).foldl (fun m f =>
  if crm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0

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
  | 512 =>
    let sh := 28 - 4 * fld w 6 8
    some ([.ldrC x9 slotXER, .log .orr (.reg x6) .zr (.reg x9) .lsr 28, .ldrC x11 slotCR] ++
      movi x12 (~~~((0xF : W) <<< sh)) ++ [lsl0 .and x11 x11 x12] ++
      movi x12 0xF ++ [lsl0 .and x6 x6 x12,
        .log .orr (.reg x11) (.reg x11) (.reg x6) .lsl (Fin.ofNat 32 sh), .strC (.reg x11) slotCR] ++
      movi x12 0x0FFFFFFF ++ [lsl0 .and x9 x9 x12, .strC (.reg x9) slotXER] ++ advance)
  | 210 => some ([ldg x0 (rD w), .strC (.reg x0) (srSlot (fld w 12 15))] ++ advance)
  | 595 => some ([.ldrC x0 (srSlot (fld w 12 15)), stg (rD w) x0] ++ advance)
  | 54 | 86 | 246 | 278 | 306 | 470 | 566 | 982 | 598 | 854 => some advance
  | _ => none

end Impl
