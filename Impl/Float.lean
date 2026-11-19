import Impl.Context

/-! Floating-point arithmetic, compares, conversions, and FPSCR moves (opcodes 59 and 63). -/
namespace Impl
open Spec Arm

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

end Impl
