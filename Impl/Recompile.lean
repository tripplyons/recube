import Impl.Tail
import Std.Data.HashSet

/-! The whole program: where blocks start (leader blocks first for I-cache density),
and lowering each block's body and ending. -/
namespace Impl
open Spec Arm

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

/-- Every word address of every text section. -/
def textPCs (img : Image) : List W :=
  img.text.toList.flatMap fun s => (List.range (s.bytes.size / 4)).map fun k => s.addr + BitVec.ofNat 32 (4 * k)

/-- Long blocks start at the entry point and at leaders; every other address gets a
one-instruction fallback block. Leaders are emitted first so hot code stays dense in
the instruction cache. -/
def rawBlocks (img : Image) : List RawBlock :=
  let pcs := textPCs img
  let ls : Std.HashSet Nat := Std.HashSet.ofList ((img.entry :: leaders img pcs).map BitVec.toNat)
  let stop := fun (a : W) => ls.contains a.toNat
  let hot := pcs.filterMap fun pc => if stop pc then rawAt img stop 64 pc else none
  let cold := pcs.filterMap fun pc => if !stop pc then rawAt img stop 1 pc else none
  hot ++ cold

def mkBlock (img : Image) (es : Array W) (idx : Std.HashMap Nat Nat) (rb : RawBlock) : Block :=
  let (items, ending) := lowerBlock img es idx rb
  let pre := compile 0 items
  { entry := rb.entry, code := (pre ++ compileEnding pre.length ending).toArray }

/-- Index of the first block for each entry address. -/
def entryIndex (es : Array W) : Std.HashMap Nat Nat :=
  es.foldr (fun e (p : Std.HashMap Nat Nat × Nat) => (p.1.insert e.toNat (p.2 - 1), p.2 - 1)) ({}, es.size) |>.1

def recompile (img : Image) : Program :=
  let raw := rawBlocks img
  let es := (raw.map RawBlock.entry).toArray
  let idx := entryIndex es
  { blocks := (raw.map (mkBlock img es idx)).toArray }

end Impl
