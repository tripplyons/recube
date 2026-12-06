import Impl.Integer
import Impl.Branch
import Impl.Paired

/-! Every instruction that does not access guest memory, by primary opcode. -/
namespace Impl
open Spec Arm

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
      some ([ldg x1 a] ++ (if ui.toNat < 4096 then .subsImm .zr x1 (ui.extractLsb' 0 12) false :: crTail (fld w 6 8) false
        else movi x2 ui ++ crCompare (fld w 6 8) false x1 (.reg x2)) ++ advance)
  | 11 => if fld w 10 10 = 1 then none else
      some ([ldg x1 a] ++ (if si.toNat < 4096 then .subsImm .zr x1 (si.extractLsb' 0 12) false :: crTail (fld w 6 8) true
        else movi x2 si ++ crCompare (fld w 6 8) true x1 (.reg x2)) ++ advance)
  | 12 => some ([ldg x1 a] ++ movi x2 si ++ [.addReg true (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++
      carryToX6 ++ setCa ++ advance)
  | 13 => some ([ldg x1 a] ++ movi x2 si ++ [.addReg true (.reg x0) (.reg x1) (.reg x2) .lsl 0, stg d x0] ++
      carryToX6 ++ setCa ++ crCompare 0 true x0 .zr ++ advance)
  | 14 => some ((if fld w 11 15 = 0 then movi x0 si else ldg x1 a :: addConst x0 x1 x2 si) ++ [stg d x0] ++ advance)
  | 15 => some ((if fld w 11 15 = 0 then movi x0 (si <<< 16) else ldg x1 a :: addConst x0 x1 x2 (si <<< 16)) ++ [stg d x0] ++ advance)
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
  | 23 =>
    some ([ldg x4 d, ldg x2 (rB w), .subReg false (.reg x5) .zr (.reg x2) .lsl 0,
        .shiftv .ror (.reg x0) (.reg x4) (.reg x5)] ++ movi x2 (Ppc.mask (fld w 21 25) (fld w 26 30)) ++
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

end Impl
