import Impl.Context

/-! Conditional branches and opcode 19: branches to LR and CTR, condition register
logic, `isync`, and `rfi`. -/
namespace Impl
open Spec Arm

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

end Impl
