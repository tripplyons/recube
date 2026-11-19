import Impl.Block
import Std.Data.HashSet
import Std.Data.HashMap

/-! The whole program: where blocks start, and the tail of each block, which jumps
straight to the likely next block instead of returning to the dispatcher. -/
namespace Impl
open Spec Arm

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
