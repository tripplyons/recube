import Spec.Render
open Spec Arm

/-! Prints one block that holds the integer, memory, and branch instruction forms, so the
assembler can check that `Spec.Render` prints each one as valid assembly:

    lake env lean --run tools/RenderCheck.lean | clang -c -x assembler -o /dev/null -

It does not cover the floating-point instructions. -/

def r (n : Nat) (h : n ≤ 26 ∧ n ≠ 18 := by decide) : Reg := ⟨Fin.ofNat 32 n, by simpa [Fin.ofNat, Nat.mod_eq_of_lt (show n < 32 by omega)] using h⟩

def main : IO Unit := do
  let a := RZ.reg (r 3); let z := RZ.zr
  let mut code : Array Instr := #[
    .movz (r 0) 0xFFFF true, .movn (r 1) 5 false, .movk (r 2) 0x1234 true,
    .addImm (r 0) (r 1) 4095 true, .subImm (r 26) (r 19) 1 false,
    .addsImm z (r 1) 7 false, .subsImm a (r 1) 7 true, .subsImm z (r 1) 0 false]
  for fl in [false, true] do
    for d in [a, z] do
      for n in [a, z] do
        for sh in [AShift.lsl, .lsr, .asr] do
          code := code ++ #[.addReg fl d n a sh 31, .subReg fl d n z sh 0]
        code := code ++ #[.adc fl d n a, .sbc fl d n z]
  for op in [LogOp.and, .bic, .orr, .orn, .eor, .eon, .ands, .bics] do
    for sh in [Shift.lsl, .lsr, .asr, .ror] do
      code := code ++ #[.log op a z a sh 13, .log op z a a sh 0]
  for sh in [Shift.lsl, .lsr, .asr, .ror] do code := code.push (.shiftv sh a a z)
  for op in [BfOp.sbfm, .bfm, .ubfm] do code := code ++ #[.bf op a a 31 0, .bf op z a 0 31, .bf op a z 5 3]
  for c in [Cond.eq, .ne, .hs, .lo, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le] do
    for op in [CselOp.csel, .csinc, .csinv, .csneg] do code := code.push (.csel op a z a c)
    code := code.push (.bcond c 0)
  code := code ++ #[.extr a a z 31, .madd a a a z, .msub z a a a, .smull (r 4) a z, .umull (r 5) z a,
    .lsr64 (r 4) (r 5) 63, .udiv a a z, .sdiv z a a, .clz a z, .rev a a,
    .ldrG .b (r 0) (r 1), .ldrG .h (r 0) (r 1), .ldrG .w (r 0) (r 1), .ldrsG .b (r 0) (r 1), .ldrsG .h (r 0) (r 1),
    .strG .b z (r 1), .strG .h a (r 1), .strG .w a (r 1), .ldrC (r 0) 63, .strC z 0, .strC a 37,
    .b 0, .cbz false (r 1) 0, .cbz true (r 1) 0, .tbz false (r 1) 31 0, .tbz true (r 1) 0 0, .jmp 1, .exit]
  IO.print (Render.program { blocks := #[{ entry := 0x80003100, code }, { entry := 0x80003104, code := #[.exit] }] })
