import Impl.Translate

/-! The code of one block: the translations of consecutive guest instructions, joined
so that only the ending updates or branches on the guest PC, with MSR[FP] checks hoisted. -/
namespace Impl
open Spec Arm

/-- The negated condition. -/
def _root_.Spec.Arm.Cond.not : Cond → Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt

/-- Instructions that fall through to the next one. -/
def isData : Instr → Bool
  | .b _ | .bcond _ _ | .cbz _ _ _ | .tbz _ _ _ _ | .jmp _ | .exit => false
  | _ => true

/-- Does `i` store to context slot `k`? -/
def writesSlot (k : Fin 2048) : Instr → Bool
  | .strC _ k' => k' == k
  | .fstrC _ k' => k.val / 2 == k'.val
  | _ => false

/-- Does `i` load context slot `k`? -/
def readsSlot (k : Fin 2048) : Instr → Bool
  | .ldrC _ k' => k' == k
  | .fldrC _ k' => k.val / 2 == k'.val
  | _ => false

/-- Code that does not touch the PC slot or write the status slot. -/
def pcFree (l : List Instr) : Bool :=
  l.all fun i => !writesSlot slotPC i && !writesSlot slotStatus i && !readsSlot slotPC i

/-- Code that ends with `advance` and, before it, does not touch the PC slot or write
the status slot. The next guest instruction can follow in the same block. -/
def chainable (body : List Instr) : Bool :=
  body.drop (body.length - 3) == advance && pcFree (body.take (body.length - 3))

/-- Chainable code without its final `advance`. -/
def preOf (body : List Instr) : List Instr := body.take (body.length - 3)

def chainableTr (t : Tr) : Bool := chainable t.body && pcFree t.pre

/-- Does a translation write MSR? -/
def writesMSR (t : Tr) : Bool :=
  (t.pre ++ preOf t.body).any (writesSlot slotMSR)

/-- The guest words and translations of a block starting at `pc`. All but the last are
chainable. Stops after `fuel` instructions, after code that is not chainable, or before
an address in `stop`. -/
def gather (img : Image) (stop : W → Bool) : Nat → W → Option (List (W × Tr))
  | 0, _ => none
  | n + 1, pc =>
    match img.fetch pc with
    | none => none
    | some w =>
      match translate w with
      | none => none
      | some t =>
        if chainableTr t && !stop (pc + 4) then
          match gather img stop n (pc + 4) with
          | some ts => some ((w, t) :: ts)
          | none => some [(w, t)]
        else some [(w, t)]

/-- One step of block code: an instruction, or a stop when `c` holds that first runs
`stub`. -/
inductive Item where
  | op (i : Instr)
  | exitIf (c : Cond) (stub : List Instr)

/-- Flat code for `items` starting at block index `o`. -/
def compile : Nat → List Item → List Instr
  | _, [] => []
  | o, .op i :: r => i :: compile (o + 1) r
  | o, .exitIf c stub :: r =>
    (.bcond c.not (o + stub.length + 2) :: stub ++ [Instr.exit]) ++ compile (o + stub.length + 2) r

/-- Stop at guest address `pc` because the guest needs its environment. -/
def stub (pc : W) : List Instr :=
  movi x3 pc ++ [Instr.strC (.reg x3) slotPC, .movz x3 3 false, .strC (.reg x3) slotStatus]

/-- Flags for MSR[FP]: `eq` holds when it is clear. Clobbers x3, x4. -/
def fpCheck : List Instr :=
  [.ldrC x3 slotMSR] ++ movi x4 ((1 : W) <<< 13) ++ [.log .ands .zr (.reg x3) (.reg x4) .lsl 0]

/-- The MSR[FP] check of a floating-point instruction at `pc`, omitted when MSR[FP] was
already verified earlier in the block. -/
def fpItems (pc : W) (t : Tr) (fpKnown : Bool) : List Item :=
  if t.fp && !fpKnown then fpCheck.map .op ++ [.exitIf .eq (stub pc)] else []

/-- Items for the instruction at `pc`, after the MSR[FP] check. When `last` is true, stores
its PC and keeps its full body; otherwise drops its PC update. -/
def trItems0 (pc : W) (t : Tr) (last : Bool) : List Item :=
  ((if last then movi x3 pc ++ [Instr.strC (.reg x3) slotPC] else []) ++ t.pre).map .op ++
  (match t.guard with | some c => [.exitIf c (stub pc)] | none => []) ++
  (if last then t.body else preOf t.body).map .op

def trItems (pc : W) (t : Tr) (last fpKnown : Bool) : List Item :=
  fpItems pc t fpKnown ++ trItems0 pc t last

/-- Split a non-empty gathered block into prefix items (all instructions before the last)
and the last instruction's PC, guest word, translation, and known-FP status. -/
def splitItems (pc : W) (fpKnown : Bool) : List (W × Tr) → Option (List Item × W × W × Tr × Bool)
  | [] => none
  | [(w, t)] => some ([], pc, w, t, fpKnown)
  | (_, t) :: r =>
    let fpNext := (fpKnown || t.fp) && !writesMSR t
    match splitItems (pc + 4) fpNext r with
    | none => none
    | some (rest, lastPC, lw, lt, lfp) =>
      some (trItems pc t false fpKnown ++ rest, lastPC, lw, lt, lfp)

/-- Every instruction in `items`, stubs included. -/
def itemInstrs : List Item → List Instr
  | [] => []
  | .op i :: r => i :: itemInstrs r
  | .exitIf _ stub :: r => stub ++ itemInstrs r

/-- A block before its ending is lowered to concrete block-index jumps. -/
structure RawBlock where
  entry : W
  pref : List Item
  lastPC : W
  lastWord : W
  lastTr : Tr
  lastFp : Bool

/-- Build a `RawBlock` starting at `pc`. -/
def rawAt (img : Image) (stop : W → Bool) (len : Nat) (pc : W) : Option RawBlock :=
  match gather img stop len pc with
  | none => none
  | some ts =>
    match splitItems pc false ts with
    | none => none
    | some (pref, lastPC, lw, lt, lfp) =>
      if (itemInstrs pref).all isData &&
         (itemInstrs (trItems lastPC lt true lfp)).all isData &&
         (itemInstrs (trItems lastPC lt false lfp)).all isData then
        some { entry := pc, pref, lastPC, lastWord := lw, lastTr := lt, lastFp := lfp }
      else none

end Impl
