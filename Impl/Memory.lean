import Impl.Context

/-! Guest memory accesses: effective addresses, the RAM check that guards each access,
integer and floating-point loads and stores, `lmw`, `stmw`, and `dcbz`. -/
namespace Impl
open Spec Arm

/-- Code for one guest instruction. `pre` changes only registers and flags. When
`guard` is `some c` and `c` holds after `pre`, the guest needs its environment and the
block stops; otherwise `body` runs. With `fp`, the block first stops for the environment
when MSR[FP] is clear. -/
structure Tr where
  pre : List Instr := []
  guard : Option Cond := none
  body : List Instr
  fp : Bool := false

/-- Flags for the address in x1: `hs` holds when it is not in main RAM. Clobbers x2, x5. -/
def ramCheck : List Instr :=
  movi x2 0x80000000 ++ [lsl0 .eor x2 x1 x2] ++ movi x5 0x04000000 ++
  [.subReg true .zr (.reg x2) (.reg x5) .lsl 0]

/-- A guest memory access with its effective address in x1. -/
def memTr (ea : List Instr) (body : List Instr) : Tr :=
  { pre := ea ++ ramCheck, guard := some .hs, body }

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

end Impl
