import Spec.Arm.State

/-! Semantics of each AArch64 instruction, and what it means to run a block. -/
namespace Spec.Arm
open Spec.Fp (D S)

/-- Semantics of the data instructions. Branches and `exit` return `none`. -/
def exec (ins : Instr) (s : State) : Option State :=
  let setRes := fun (d : RZ) (p : W × Bool × Bool × Bool × Bool) (fl : Bool) =>
    let s' := s.w d p.1
    if fl then s'.flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s'
  match ins with
  | .movz d imm hw => some (s.w (.reg d) (imm.setWidth 32 <<< (if hw then 16 else 0)))
  | .movn d imm hw => some (s.w (.reg d) (~~~(imm.setWidth 32 <<< (if hw then 16 else 0))))
  | .movk d imm hw =>
    let sh := if hw then 16 else 0
    let old := s.r (.reg d)
    some (s.w (.reg d) ((old &&& ~~~((0xFFFF : W) <<< sh)) ||| (imm.setWidth 32 <<< sh)))
  | .addImm d n imm sh =>
    some (s.w (.reg d) (s.r (.reg n) + (imm.setWidth 32 <<< (if sh then 12 else 0))))
  | .subImm d n imm sh =>
    some (s.w (.reg d) (s.r (.reg n) - (imm.setWidth 32 <<< (if sh then 12 else 0))))
  | .addsImm d n imm sh =>
    some (setRes d (addWithCarry (s.r (.reg n)) (imm.setWidth 32 <<< (if sh then 12 else 0)) false) true)
  | .subsImm d n imm sh =>
    some (setRes d (addWithCarry (s.r (.reg n)) (~~~(imm.setWidth 32 <<< (if sh then 12 else 0))) true) true)
  | .addReg fl d n m sh amt =>
    some (setRes d (addWithCarry (s.r n) (sh.toShift.apply (s.r m) amt.val) false) fl)
  | .subReg fl d n m sh amt =>
    some (setRes d (addWithCarry (s.r n) (~~~(sh.toShift.apply (s.r m) amt.val)) true) fl)
  | .adc fl d n m => some (setRes d (addWithCarry (s.r n) (s.r m) s.c) fl)
  | .sbc fl d n m => some (setRes d (addWithCarry (s.r n) (~~~(s.r m)) s.c) fl)
  | .log op d n m sh amt =>
    let r := op.apply (s.r n) (sh.apply (s.r m) amt.val)
    let s' := s.w d r
    some (if op.setsFlags then s'.flags r.msb (decide (r = 0)) false false else s')
  | .shiftv sh d n m => some (s.w d (sh.apply (s.r n) ((s.r m).toNat % 32)))
  | .bf op d n immr imms =>
    let (wmask, tmask) := bfMasks immr.val imms.val
    let src := s.r n
    let dst : W := if op = .bfm then s.r d else 0
    let bot := (dst &&& ~~~wmask) ||| (src.rotateRight immr.val &&& wmask)
    let top : W := if op = .sbfm then (if src.getLsbD imms.val then BitVec.allOnes 32 else 0) else dst
    some (s.w d ((top &&& ~~~tmask) ||| (bot &&& tmask)))
  | .extr d n m lsb => some (s.w d (((s.r n ++ s.r m) >>> lsb.val).setWidth 32))
  | .csel op d n m c => some (s.w d (if c.holds s then s.r n else op.alt (s.r m)))
  | .madd d n m a => some (s.w d (s.r a + s.r n * s.r m))
  | .msub d n m a => some (s.w d (s.r a - s.r n * s.r m))
  | .smull d n m => some (s.wx d (BitVec.ofInt 64 ((s.r n).toInt * (s.r m).toInt)))
  | .umull d n m => some (s.wx d (BitVec.ofNat 64 ((s.r n).toNat * (s.r m).toNat)))
  | .lsr64 d n amt => some (s.wx d (s.x n.idx >>> amt.val))
  | .udiv d n m => some (s.w d (if s.r m = 0 then 0 else s.r n / s.r m))
  | .sdiv d n m =>
    some (s.w d (if s.r m = 0 then 0 else BitVec.ofInt 32 ((s.r n).toInt.tdiv (s.r m).toInt)))
  | .clz d n =>
    let v := s.r n
    some (s.w d (if v = 0 then 32 else BitVec.ofNat 32 (31 - Nat.log2 v.toNat)))
  | .rev d n => some (s.w d (bswap32 (s.r n)))
  | .ldrG sz d a => some (s.w (.reg d) (loadLE sz s.mem (s.r (.reg a))))
  | .ldrsG sz d a => some (s.w (.reg d) (loadSE sz s.mem (s.r (.reg a))))
  | .strG sz src a => some { s with mem := storeLE sz s.mem (s.r (.reg a)) (s.r src) }
  | .ldrC d slot => some (s.w (.reg d) (s.ctx slot))
  | .strC src slot => some { s with ctx := fun i => if i = slot then s.r src else s.ctx i }
  | .fldrC d k =>
    some (s.wd d (s.ctx ⟨2 * k.val + 1, by omega⟩ ++ s.ctx ⟨2 * k.val, by omega⟩))
  | .fstrC n k =>
    let v := s.d n
    some { s with ctx := fun i =>
      if i.val = 2 * k.val then v.extractLsb' 0 32
      else if i.val = 2 * k.val + 1 then v.extractLsb' 32 32 else s.ctx i }
  | .fmovDX d n => some (s.wd d (s.rx n))
  | .fmovXD d n => some (s.wx d (s.d n))
  | .fmovSW d n => some (s.ws d (s.r n))
  | .fmovWS d n => some (s.w (.reg d) (s.rs n))
  | .fop1 op d n => some (s.wd d (op.apply (s.d n)))
  | .fop2 op dbl d n m =>
    some (if dbl then s.wd d (op.apply (s.d n) (s.d m)) else s.ws d (op.applyS (s.rs n) (s.rs m)))
  | .fop3 op d n m a => some (s.wd d (op.apply (s.d n) (s.d m) (s.d a)))
  | .fcvtSD d n => some (s.ws d (Fp.toS (s.d n)))
  | .fcvtDS d n => some (s.wd d (Fp.ofS (s.rs n)))
  | .fcmp n m => let f := fcmpFlags (Fp.cmp (s.d n) (s.d m)); some (s.flags f.1 f.2.1 f.2.2.1 f.2.2.2)
  | .fcmpZ n => let f := fcmpFlags (Fp.cmp (s.d n) Fp.zero); some (s.flags f.1 f.2.1 f.2.2.1 f.2.2.2)
  | .fcsel d n m c => some (s.wd d (if c.holds s then s.d n else s.d m))
  | .fcvtzs d n dbl => some (s.w d (Fp.cvtzs (if dbl then s.d n else Fp.ofS (s.rs n))))
  | .fcvtns d n => some (s.w d (Fp.cvtns (s.d n)))
  | .scvtf d n dbl => some (if dbl then s.wd d (Fp.ofInt (s.r n)) else s.ws d (Fp.ofIntS (s.r n)))
  | .log64 op d n m sh amt =>
    let r := op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val)
    let s' := s.wx' d r
    some (if op.setsFlags then s'.flags r.msb (decide (r = 0)) false false else s')
  | .movz64 d imm hw => some (s.wx d (imm.setWidth 64 <<< (16 * hw.val)))
  | .movk64 d imm hw =>
    let sh := 16 * hw.val
    some (s.wx d ((s.x d.idx &&& ~~~((0xFFFF : BitVec 64) <<< sh)) ||| (imm.setWidth 64 <<< sh)))
  | .rev64 d n => some (s.wx d (bswap64 (s.x n.idx)))
  | .ldrG64 d a => some (s.wx d (loadLE64 s.mem (s.r (.reg a))))
  | .strG64 src a => some { s with mem := storeLE64 s.mem (s.r (.reg a)) (s.rx src) }
  | .b _ | .bcond _ _ | .cbz _ _ _ | .tbz _ _ _ _ | .jmp _ | .exit => none

/-- Where control goes after instruction `i` of block `blk`. `none` for `exit`. -/
def next (ins : Instr) (blk i : Nat) (s : State) : Option (Nat × Nat × State) :=
  match ins with
  | .b t => some (blk, t, s)
  | .bcond c t => some (blk, if c.holds s then t else i + 1, s)
  | .cbz nz r t => some (blk, if decide (s.r (.reg r) ≠ 0) == nz then t else i + 1, s)
  | .tbz nz r bit t => some (blk, if (s.r (.reg r)).getLsbD bit.val == nz then t else i + 1, s)
  | .jmp j => some (j, 0, s)
  | .exit => none
  | ins => (exec ins s).map fun s' => (blk, i + 1, s')

/-- `Run p blk i s t`: execution from instruction `i` of block `blk` in state `s`
reaches an `exit` in state `t`. Running off the end of a block has no rule. -/
inductive Run (p : Program) : Nat → Nat → State → State → Prop where
  | exit : p.fetch blk i = some .exit → Run p blk i s s
  | step : p.fetch blk i = some ins → next ins blk i s = some (blk', i', s') →
      Run p blk' i' s' t → Run p blk i s t

end Spec.Arm
