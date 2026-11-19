import Impl.Memory
import Impl.Float

/-! Paired-single loads and stores (`psq_l`, `psq_lu`, `psq_st`, `psq_stu`).

The GQR is read at run time. `pre` leaves the quantization type in x9 and sets the
`hs` guard when the address is outside RAM or the type is undefined (1-3). -/
namespace Impl
open Spec Arm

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

end Impl
