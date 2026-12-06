import Impl.Block
import Std.Data.HashMap

/-! Block endings: direct jumps, direct conditional/unconditional branches without
maintaining `slotPC` on the hot path, fast `blr`/`bctr`, and the general guard tail. -/
namespace Impl
open Spec Arm

/-- Jumps to known blocks. Each guard compares the guest PC in x0 with `t` and jumps
to block `j` on a match. `base` is the index of the first guard in the block. -/
def guards (base : Nat) : List (W × Nat) → List Instr
  | [] => [Instr.exit]
  | (t, j) :: g =>
    let m := movi x1 t
    let step := m.length + 3
    m ++ [.log .eor (.reg x2) (.reg x0) (.reg x1) .lsl 0, .cbz true x2 (base + step), .jmp j] ++
      guards (base + step) g

/-- General block tail at index `L`: exit if the guest stopped, else try the guards. -/
def tail (L : Nat) (g : List (W × Nat)) : List Instr :=
  [.ldrC x0 slotStatus, .cbz false x0 (L + 3), Instr.exit, .ldrC x0 slotPC] ++ guards (L + 4) g

/-- Likely guest PCs after the instruction at `pc`: a direct branch target first. -/
def succs (img : Image) (pc : W) : List W :=
  match img.fetch pc with
  | none => []
  | some w =>
    match fld w 0 5 with
    | 16 => [(if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32, pc + 4]
    | 18 => [(if fld w 30 30 = 1 then 0 else pc) + (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32]
    | _ => [pc + 4]

/-- Look up the block index for guest entry `t`, checking that `es[j]? = some t`. -/
def lookupTarget (es : Array W) (idx : Std.HashMap Nat Nat) (t : W) : Option Nat :=
  match idx.get? t.toNat with
  | some j => if es[j]? = some t then some j else none
  | none => none

/-- Guards for a block whose last guest instruction is at `last`. -/
def jumps (img : Image) (es : Array W) (idx : Std.HashMap Nat Nat) (last : W) : List (W × Nat) :=
  (succs img last).filterMap fun t => (lookupTarget es idx t).map (t, ·)

/-- Cold stop stub: write `pc` to `slotPC` and return to the dispatcher. -/
def stopAt (pc : W) : List Instr :=
  movi x3 pc ++ [.strC (.reg x3) slotPC, .exit]

/-- Optional LR update for branch-and-link endings. -/
def setLrCode : Option W → List Instr
  | none => []
  | some v => movi x7 v ++ [.strC (.reg x7) slotLR]

/-- How a block terminates after its prefix items. -/
inductive Ending where
  /-- Last instruction was chainable and included in `items` without `advance`; jump to `jF`. -/
  | directJump (nextPC : W) (jF : Nat)
  /-- Last instruction is `b`/`bl` (or unconditional `bc`); jump straight to `jT`. -/
  | branchUncond (lastPC : W) (lrVal : Option W) (jT : Nat)
  /-- Last instruction is CR-only `bc`/`bcl`; `inv` = true means branch when CR bit is 0. -/
  | branchCr (lastPC : W) (lrVal : Option W) (bit : Fin 32) (inv : Bool) (jT jF : Nat)
  /-- Last instruction is CTR-only `bc`/`bcl`; `nzFall` = false for `bdnz`, true for `bdz`. -/
  | branchCtr (lastPC : W) (lrVal : Option W) (nzFall : Bool) (jT jF : Nat)
  /-- Last instruction is unconditional `blr` or `bctr` (`lk = false`). -/
  | indirectReg (slot : Fin 2048)
  /-- Fallback: last instruction is included in `items` with `last = true`, followed by `tail`. -/
  | general (g : List (W × Nat))

/-- Compile an `Ending` starting at instruction offset `L`. -/
def compileEnding (L : Nat) : Ending → List Instr
  | .directJump nextPC jF =>
    [.ldrC x0 slotStatus, .cbz true x0 (L + 3), .jmp jF] ++ stopAt nextPC
  | .branchUncond lastPC lrVal jT =>
    let lr := setLrCode lrVal
    let stopOff := L + 3 + lr.length
    [.ldrC x0 slotStatus, .cbz true x0 stopOff] ++ lr ++ [.jmp jT] ++ stopAt lastPC
  | .branchCr lastPC lrVal bit inv jT jF =>
    let lr := setLrCode lrVal
    let fallOff := L + 5 + lr.length
    let stopOff := fallOff + 1
    [.ldrC x0 slotStatus, .cbz true x0 stopOff] ++ lr ++
    [.ldrC x9 slotCR, .tbz inv x9 bit fallOff, .jmp jT, .jmp jF] ++ stopAt lastPC
  | .branchCtr lastPC lrVal nzFall jT jF =>
    let lr := setLrCode lrVal
    let fallOff := L + 7 + lr.length
    let stopOff := fallOff + 1
    [.ldrC x0 slotStatus, .cbz true x0 stopOff] ++ lr ++
    [.ldrC x5 slotCTR, .subImm x5 x5 1 false, .strC (.reg x5) slotCTR, .cbz nzFall x5 fallOff,
     .jmp jT, .jmp jF] ++ stopAt lastPC
  | .indirectReg slot =>
    [.ldrC x6 slot, .movn x2 3 false, lsl0 .and x6 x6 x2, .strC (.reg x6) slotPC, .exit]
  | .general g => tail L g

/-- Choose the items and `Ending` for a `RawBlock`. -/
def lowerBlock (img : Image) (es : Array W) (idx : Std.HashMap Nat Nat) (rb : RawBlock) :
    List Item × Ending :=
  let w := rb.lastWord
  let pc := rb.lastPC
  let op := fld w 0 5
  if chainableTr rb.lastTr then
    match lookupTarget es idx (pc + 4) with
    | some jF => (rb.pref ++ trItems pc rb.lastTr false rb.lastFp, .directJump (pc + 4) jF)
    | none => (rb.pref ++ trItems pc rb.lastTr true rb.lastFp, .general (jumps img es idx pc))
  else if op = 18 then
    let li : W := (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32
    let target := (if fld w 30 30 = 1 then 0 else pc) + li
    let lrVal := if fld w 31 31 = 1 then some (pc + 4) else none
    match lookupTarget es idx target with
    | some jT => (rb.pref, .branchUncond pc lrVal jT)
    | none => (rb.pref ++ trItems pc rb.lastTr true rb.lastFp, .general (jumps img es idx pc))
  else if op = 16 then
    let bo := fld w 6 10
    let bi := fld w 11 15
    let bd : W := (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32
    let target := (if fld w 30 30 = 1 then 0 else pc) + bd
    let lrVal := if fld w 31 31 = 1 then some (pc + 4) else none
    match lookupTarget es idx target, lookupTarget es idx (pc + 4) with
    | some jT, some jF =>
      if bo &&& 4 ≠ 0 && bo &&& 16 ≠ 0 then
        (rb.pref, .branchUncond pc lrVal jT)
      else if bo &&& 4 ≠ 0 && bo &&& 16 = 0 then
        (rb.pref, .branchCr pc lrVal (Fin.ofNat 32 (31 - bi)) (bo &&& 8 = 0) jT jF)
      else if bo &&& 4 = 0 && bo &&& 16 ≠ 0 then
        (rb.pref, .branchCtr pc lrVal (bo &&& 2 ≠ 0) jT jF)
      else
        (rb.pref ++ trItems pc rb.lastTr true rb.lastFp, .general (jumps img es idx pc))
    | _, _ => (rb.pref ++ trItems pc rb.lastTr true rb.lastFp, .general (jumps img es idx pc))
  else if op = 19 && (fld w 21 30 = 16 || fld w 21 30 = 528) &&
      fld w 6 10 &&& 4 ≠ 0 && fld w 6 10 &&& 16 ≠ 0 && fld w 31 31 = 0 then
    (rb.pref, .indirectReg (if fld w 21 30 = 16 then slotLR else slotCTR))
  else
    (rb.pref ++ trItems pc rb.lastTr true rb.lastFp, .general (jumps img es idx pc))

end Impl
