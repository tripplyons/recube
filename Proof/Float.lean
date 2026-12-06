import Proof.Integer

/-! Floating-point registers in the context, and the opcode 59 and 63 translations. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

def fsto (s : State) (k : Fin 1024) (v : Fp.D) : State :=
  { s with ctx := fun i => if i.val = 2 * k.val then v.extractLsb' 0 32
      else if i.val = 2 * k.val + 1 then v.extractLsb' 32 32 else s.ctx i }

section
variable {s : State}
@[simp] theorem exec_fstrC (n : FReg) (k : Fin 1024) : exec (.fstrC n k) s = some (fsto s k (s.d n)) := by
  rw [exec]; rfl
@[simp] theorem exec_fldrC0 (d : FReg) (i : Fin 32) :
    exec (.fldrC d (ps0K i)) s = some (s.wd d ((toPpc s).ps0 i)) := by
  rw [exec]; simp only [toPpc, ps0K]; congr 3 <;> (apply congrArg; apply Fin.ext; simp; omega)
@[simp] theorem exec_fmovDX (d : FReg) (n : RZ) : exec (.fmovDX d n) s = some (s.wd d (s.rx n)) := by rw [exec]
@[simp] theorem exec_fmovXD (d : Reg) (n : FReg) : exec (.fmovXD d n) s = some (s.wx d (s.d n)) := by rw [exec]
@[simp] theorem exec_fmovSW (d : FReg) (n : RZ) : exec (.fmovSW d n) s = some (s.ws d (s.r n)) := by rw [exec]
@[simp] theorem exec_fmovWS (d : Reg) (n : FReg) : exec (.fmovWS d n) s = some (s.w (.reg d) (s.rs n)) := by rw [exec]
@[simp] theorem exec_fop1 (op : FOp1) (d n : FReg) : exec (.fop1 op d n) s = some (s.wd d (op.apply (s.d n))) := by rw [exec]
@[simp] theorem exec_fop2 (op : FOp2) (d n m : FReg) :
    exec (.fop2 op true d n m) s = some (s.wd d (op.apply (s.d n) (s.d m))) := by rw [exec]; rfl
@[simp] theorem exec_fop3 (op : FOp3) (d n m a : FReg) :
    exec (.fop3 op d n m a) s = some (s.wd d (op.apply (s.d n) (s.d m) (s.d a))) := by rw [exec]
@[simp] theorem exec_fcvtSD (d n : FReg) : exec (.fcvtSD d n) s = some (s.ws d (Fp.toS (s.d n))) := by rw [exec]
@[simp] theorem exec_fcvtDS (d n : FReg) : exec (.fcvtDS d n) s = some (s.wd d (Fp.ofS (s.rs n))) := by rw [exec]
@[simp] theorem exec_fcmp (n m : FReg) : exec (.fcmp n m) s =
    some (s.flags (fcmpFlags (Fp.cmp (s.d n) (s.d m))).1 (fcmpFlags (Fp.cmp (s.d n) (s.d m))).2.1
      (fcmpFlags (Fp.cmp (s.d n) (s.d m))).2.2.1 (fcmpFlags (Fp.cmp (s.d n) (s.d m))).2.2.2) := by rw [exec]
@[simp] theorem exec_fcmpZ (n : FReg) : exec (.fcmpZ n) s =
    some (s.flags (fcmpFlags (Fp.cmp (s.d n) Fp.zero)).1 (fcmpFlags (Fp.cmp (s.d n) Fp.zero)).2.1
      (fcmpFlags (Fp.cmp (s.d n) Fp.zero)).2.2.1 (fcmpFlags (Fp.cmp (s.d n) Fp.zero)).2.2.2) := by rw [exec]
@[simp] theorem exec_fcsel (d n m : FReg) (c : Cond) :
    exec (.fcsel d n m c) s = some (s.wd d (if c.holds s then s.d n else s.d m)) := by rw [exec]
@[simp] theorem exec_fcvtzs (d : RZ) (n : FReg) :
    exec (.fcvtzs d n true) s = some (s.w d (Fp.cvtzs (s.d n))) := by rw [exec]; rfl
@[simp] theorem exec_fcvtns (d : RZ) (n : FReg) : exec (.fcvtns d n) s = some (s.w d (Fp.cvtns (s.d n))) := by rw [exec]
@[simp] theorem exec_log64 (op : LogOp) (d n m : RZ) (sh : Shift) (amt : Fin 64) :
    exec (.log64 op d n m sh amt) s = some (
      if op.setsFlags then (s.wx' d (op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val))).flags
        (op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val)).msb
        (decide (op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val) = 0)) false false
      else s.wx' d (op.apply64 (s.rx n) (sh.apply64 (s.rx m) amt.val))) := by rw [exec]
@[simp] theorem exec_movz64 (d : Reg) (imm : BitVec 16) (hw : Fin 4) :
    exec (.movz64 d imm hw) s = some (s.wx d (imm.setWidth 64 <<< (16 * hw.val))) := by rw [exec]
@[simp] theorem exec_movk64 (d : Reg) (imm : BitVec 16) (hw : Fin 4) :
    exec (.movk64 d imm hw) s = some (s.wx d ((s.x d.idx &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw.val))) |||
      (imm.setWidth 64 <<< (16 * hw.val)))) := by rw [exec]
@[simp] theorem exec_rev64 (d n : Reg) : exec (.rev64 d n) s = some (s.wx d (bswap64 (s.x n.idx))) := by rw [exec]
@[simp] theorem exec_ldrG64 (d a : Reg) :
    exec (.ldrG64 d a) s = some (s.wx d (loadLE64 s.mem (s.r (.reg a)))) := by rw [exec]
@[simp] theorem exec_strG64 (src : RZ) (a : Reg) :
    exec (.strG64 src a) s = some (setMem s (storeLE64 s.mem (s.r (.reg a)) (s.rx src))) := by rw [exec]; rfl
end

@[simp] theorem fsto_d (s : State) (k : Fin 1024) (v : Fp.D) : (fsto s k v).d = s.d := rfl
@[simp] theorem fsto_x (s : State) (k : Fin 1024) (v : Fp.D) : (fsto s k v).x = s.x := rfl
@[simp] theorem fsto_mem (s : State) (k : Fin 1024) (v : Fp.D) : (fsto s k v).mem = s.mem := rfl
@[simp] theorem fsto_r (s : State) (k : Fin 1024) (v : Fp.D) (e : RZ) : (fsto s k v).r e = s.r e := by
  cases e <;> rfl
@[simp] theorem fsto_rx (s : State) (k : Fin 1024) (v : Fp.D) (e : RZ) : (fsto s k v).rx e = s.rx e := by
  cases e <;> rfl

theorem halves (v : Fp.D) : v.extractLsb' 32 32 ++ v.extractLsb' 0 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32
  · simp [h]
  · simp [h]; rw [show 32 + (i - 32) = i by omega]; simp; omega

macro "fneg" : tactic => `(tactic| (rw [if_neg (by (try simp); omega), if_neg (by (try simp); omega)]))

theorem toPpc_fsto0 (s : State) (i : Fin 32) (v : Fp.D) :
    toPpc (fsto s (ps0K i) v) = { toPpc s with ps0 := fun j => if j = i then v else (toPpc s).ps0 j } := by
  simp only [toPpc, fsto, ps0K, Ppc.State.mk.injEq]
  have hi := i.isLt
  refine ⟨?g, ?p0, ?p1, ?cr, ?xer, ?lr, ?ctr, ?fp, ?msr, ?pc, ?st, ?sr, ?spr, trivial⟩
  case p0 =>
    funext j; have := j.isLt
    by_cases hj : j = i
    · subst hj; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos rfl]; exact halves v
    · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hj]
  case p1 => funext j; have := j.isLt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  case g => funext j; have := j.isLt; fneg
  case sr => funext j; have := j.isLt; fneg
  case spr => funext j; have := j.isLt; fneg
  all_goals fneg

theorem toPpc_fsto1 (s : State) (i : Fin 32) (v : Fp.D) :
    toPpc (fsto s (ps1K i) v) = { toPpc s with ps1 := fun j => if j = i then v else (toPpc s).ps1 j } := by
  simp only [toPpc, fsto, ps1K, Ppc.State.mk.injEq]
  have hi := i.isLt
  refine ⟨?g, ?p0, ?p1, ?cr, ?xer, ?lr, ?ctr, ?fp, ?msr, ?pc, ?st, ?sr, ?spr, trivial⟩
  case p1 =>
    funext j; have := j.isLt
    by_cases hj : j = i
    · subst hj; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos rfl]; exact halves v
    · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hj]
  case p0 => funext j; have := j.isLt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  case g => funext j; have := j.isLt; fneg
  case sr => funext j; have := j.isLt; fneg
  case spr => funext j; have := j.isLt; fneg
  all_goals fneg

attribute [simp] toPpc_fsto0 toPpc_fsto1

@[simp] theorem wd_d (s : State) (d i : FReg) (v : Fp.D) : (s.wd d v).d i = if i = d then v else s.d i := rfl
@[simp] theorem wx_d (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).d = s.d := rfl
@[simp] theorem w_d (s : State) (d : RZ) (v : W) : (s.w d v).d = s.d := by cases d <;> rfl
@[simp] theorem flags_d (s : State) (n z c v : Bool) : (s.flags n z c v).d = s.d := rfl
@[simp] theorem setCtx_d' (s : State) (k : Fin 2048) (v : W) (i : FReg) : (setCtx s k v).d i = s.d i := rfl
@[simp] theorem wd_n' (s : State) (d : FReg) (v : Fp.D) : (s.wd d v).v = s.v := rfl
@[simp] theorem wx_rx_same (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).rx (.reg d) = v := by
  simp [State.wx, State.rx]

@[simp] theorem sw_sw (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; try omega

theorem cmp_self_un (x : Fp.D) : (fcmpFlags (Fp.cmp x x)).2.2.2 = Fp.isNaN x := by
  unfold Fp.cmp; by_cases h : Fp.isNaN x <;> simp [h, fcmpFlags]

theorem one_bits : ((0x3FF0 : BitVec 16).setWidth 64 <<< (16 * (3 : Fin 4).val)) = Fp.one := by decide

theorem fsel_flags (a b c : Fp.D) :
    (if (fcmpFlags (Fp.cmp a Fp.zero)).1 = (fcmpFlags (Fp.cmp a Fp.zero)).2.2.2 then c else b) = Ppc.fsel a b c := by
  cases h : Fp.cmp a Fp.zero <;> simp [Ppc.fsel, h, fcmpFlags]

theorem signBit_eq : Fp.signBit = BitVec.twoPow 64 63 := by decide

theorem neg_abs (x : Fp.D) : Fp.neg (Fp.abs x) = Fp.nabs x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Fp.neg, Fp.abs, Fp.nabs, signBit_eq, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, BitVec.getLsbD_twoPow]
  by_cases h : 63 = i
  · subst h; simp
  · simp [h]; omega

@[simp] theorem w_rx_same (s : State) (d : Reg) (v : W) : (s.w (.reg d) v).rx (.reg d) = v.setWidth 64 := by
  simp [State.w, State.rx]
@[simp] theorem w_rx_other (s : State) (d e : Reg) (v : W) (h : d.idx.val ≠ e.idx.val) :
    (s.w (.reg d) v).rx (.reg e) = s.rx (.reg e) := by
  have : e.idx ≠ d.idx := fun h' => h (by rw [h'])
  simp [State.w, State.rx, this]

theorem pack (a b : W) : a.setWidth 64 ||| (b.setWidth 64 <<< 32) = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp [h]; omega
  · have h1 : i - 32 < 64 := by omega
    simp [h, h1, BitVec.getLsbD_of_ge a i (by omega)]; omega

@[simp] theorem flags_rx (s : State) (n z c v : Bool) (e : RZ) : (s.flags n z c v).rx e = s.rx e := by
  cases e <;> rfl
@[simp] theorem wd_rx (s : State) (d : FReg) (x : Fp.D) (e : RZ) : (s.wd d x).rx e = s.rx e := by
  cases e <;> rfl
@[simp] theorem wd_r' (s : State) (d : FReg) (x : Fp.D) (e : RZ) : (s.wd d x).r e = s.r e := by
  cases e <;> rfl
@[simp] theorem rx_zr (s : State) : s.rx .zr = 0 := rfl
@[simp] theorem wx'_zr (s : State) (v : BitVec 64) : s.wx' .zr v = s := rfl
@[simp] theorem setMem_d (s : State) (m : Mem) : (setMem s m).d = s.d := rfl
@[simp] theorem setMem_rx (s : State) (m : Mem) (e : RZ) : (setMem s m).rx e = s.rx e := by cases e <;> rfl
@[simp] theorem rs_eq (s : State) (n : FReg) : s.rs n = (s.d n).setWidth 32 := rfl
@[simp] theorem wx_rx_other (s : State) (d e : Reg) (v : BitVec 64) (h : d.idx.val ≠ e.idx.val) :
    (s.wx d v).rx (.reg e) = s.rx (.reg e) := by
  have : e.idx ≠ d.idx := fun h' => h (by rw [h'])
  simp [State.wx, State.rx, this]
@[simp] theorem wx'_reg (s : State) (d : Reg) (v : BitVec 64) : s.wx' (.reg d) v = s.wx d v := rfl
@[simp] theorem wx_r_view (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).r (.reg d) = v.setWidth 32 := by
  simp [State.wx, State.r]
@[simp] theorem msb_shr63 (x : Fp.D) : (x >>> 63).setWidth 32 = if x.msb then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h : i = 0
  · subst h; cases x.getLsbD 63 <;> simp
  · have h1 : ¬ (63 + i < 64) := by omega
    cases x.getLsbD 63 <;> simp [h, h1, hi, BitVec.getLsbD_of_ge x (63 + i) (by omega)] <;>
      (rw [show (1#32).getLsbD i = false from by simp [h]])

theorem ctiw_pack (i : W) (m : Bool) :
    i.setWidth 64 ||| ((4294443008#64 ||| (if i = 0#32 then (if m = true then 1#32 else 0#32) else 0#32).setWidth 64) <<< 32) =
      (if i = 0#32 ∧ m = true then 4294443009#32 else 4294443008#32) ++ i := by
  have e : ∀ c : W, (4294443008#64 ||| c.setWidth 64) = (4294443008#32 ||| c).setWidth 64 := by
    intro c; rw [BitVec.setWidth_or]; rfl
  rw [e, pack]; congr 1; by_cases h : i = 0#32 <;> cases m <;> simp [h] <;> decide

theorem mffs_pack' (a : W) : a.setWidth 64 ||| 18444492273895866368#64 = 4294443008#32 ++ a := by
  rw [← pack]; rfl

theorem mffs_pack (a : W) :
    LogOp.orr.apply64 (a.setWidth 64) (Shift.lsl.apply64 4294443008#64 32) = 4294443008#32 ++ a := by
  rw [← pack]; rfl
@[simp] theorem wx'_rx_same (s : State) (d : Reg) (v : BitVec 64) : (s.wx' (.reg d) v).rx (.reg d) = v := by
  simp [State.wx', State.wx, State.rx]

@[simp] theorem ctx_ps0Lo (s : State) (i : Fin 32) : s.ctx (ps0Lo i) = ((toPpc s).ps0 i).extractLsb' 0 32 := by
  simp only [toPpc, ps0Lo]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hj]

section
variable {s : State}
@[simp] theorem exec_fop2S (op : FOp2) (d n m : FReg) :
    exec (.fop2 op false d n m) s = some (s.ws d (op.applyS (s.rs n) (s.rs m))) := by rw [exec]; rfl
@[simp] theorem exec_fcvtzsS (d : RZ) (n : FReg) :
    exec (.fcvtzs d n false) s = some (s.w d (Fp.cvtzs (Fp.ofS (s.rs n)))) := by rw [exec]; rfl
@[simp] theorem exec_scvtfS (d : FReg) (n : RZ) :
    exec (.scvtf d n false) s = some (s.ws d (Fp.ofIntS (s.r n))) := by rw [exec]; rfl
@[simp] theorem exec_fldrC1 (d : FReg) (i : Fin 32) :
    exec (.fldrC d (ps1K i)) s = some (s.wd d ((toPpc s).ps1 i)) := by
  rw [exec]; simp only [toPpc, ps1K]; congr 3 <;> (apply congrArg; apply Fin.ext; simp; omega)
end

set_option hygiene false in
macro "fpsimp" : tactic => `(tactic| (simp [h31, State.rs, Cond.holds,
  FOp1.apply, FOp2.apply, FOp3.apply, roundS0, negNum0, oneD, ldF, stF, stF1, rA, rB, rC, rD, advance,
  Ppc.State.next, Ppc.State.setPs0, Ppc.State.setPs, Fp.roundS, Ppc.negNum, Ppc.setCrBit, Ppc.setCrField, cmp_self_un, ctiwCode, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, Ppc.ctiw, neg_abs, pack, mffs_pack, mffs_pack', ctiw_pack, Fp.one, fsel_flags]))

theorem arith63_ok (w : W) (s : State) (hop : fld w 0 5 = 63) (c : List Instr) (h : fpArith w false = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  unfold fpArith at h
  have h31 : ¬ fld w 31 31 = 1 := by intro h1; simp [h1] at h
  simp only [h31, if_false, Bool.false_eq_true, Option.map, List.append_nil] at h
  simp only [Ppc.execCore, hop, Ppc.fp63]
  generalize hk : fld w 26 30 = k at h ⊢
  split at h <;> rename_i hm <;> (try simp at h) <;> (try subst h) <;> revert hm <;>
  split <;> intro hm <;> simp at hm <;> subst hm <;> fpsimp

theorem fpccTail_ctx (f : Nat) (s : State) :
    (execAll (fpccTail f) s).ctx = (setCtx s slotCR (Ppc.setCrField (toPpc s).cr f
      (Ppc.crValue (Cond.mi.holds s) (Cond.gt.holds s) s.z s.v))).ctx := by
  simp [fpccTail, Ppc.setCrField, Cond.holds]
  rw [← BitVec.rotateRight_mod_eq_rotateRight, bfm_cr4]
  congr 2; congr 2; congr 1
  cases s.n <;> cases s.z <;> cases s.c <;> cases s.v <;> decide

theorem fpccTail_mem (f : Nat) (s : State) : (execAll (fpccTail f) s).mem = s.mem := by
  simp [fpccTail]

theorem crValue_fcmp (c : Fp.Cmp) :
    Ppc.crValue (fcmpFlags c).1 (!(fcmpFlags c).2.1 && (fcmpFlags c).1 == (fcmpFlags c).2.2.2)
      (fcmpFlags c).2.1 (fcmpFlags c).2.2.2 = Ppc.fpcc c := by
  cases c <;> decide

@[simp] theorem toPpc_fpCompare (f : Nat) (a b : Fin 32) (s : State) :
    toPpc (execAll (fpCompare f a b) s) =
      { toPpc s with cr := Ppc.setCrField (toPpc s).cr f (Ppc.fpcc (Fp.cmp ((toPpc s).ps0 a) ((toPpc s).ps0 b))) } := by
  rw [← toPpc_setCtx_cr]
  apply toPpc_ext
  · simp only [fpCompare, ldF, execAll_append, execAll_cons, execAll, exec_fldrC0, exec_fcmp, Option.getD_some]
    rw [fpccTail_ctx]
    simp only [toPpc_flags, toPpc_wd, Cond.holds, flags_n, flags_z, flags_v, flags_d, wd_d]
    simp [crValue_fcmp]
  · simp only [fpCompare, ldF, execAll_append, execAll_cons, execAll, exec_fldrC0, exec_fcmp, Option.getD_some]
    rw [fpccTail_mem]; simp

theorem arith59_ok (w : W) (s : State) (hop : fld w 0 5 = 59) (c : List Instr) (h : fpArith w true = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  unfold fpArith at h
  have h31 : ¬ fld w 31 31 = 1 := by intro h1; simp [h1] at h
  simp only [h31, if_false, if_true, Option.map] at h
  simp only [Ppc.execCore, hop, Ppc.fp59]
  generalize hk : fld w 26 30 = k at h ⊢
  split at h <;> rename_i hm <;> (try simp at h) <;> (try subst h) <;> revert hm <;>
  split <;> intro hm <;> simp at hm <;> subst hm <;> fpsimp

theorem fp63_ok (w : W) (s : State) (hop : fld w 0 5 = 63) (c : List Instr) (h : Impl.fp63 w = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  unfold Impl.fp63 at h
  cases ha : fpArith w false with
  | some c' => rw [ha] at h; simp only [Option.some.injEq] at h; subst h; exact arith63_ok w s hop c' ha
  | none =>
  rw [ha] at h
  have h31 : ¬ fld w 31 31 = 1 := by intro h1; simp [h1] at h
  have hn : fld w 26 30 ∉ [18, 20, 21, 23, 25, 26, 28, 29, 30, 31] := by
    intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm|hm <;> simp [fpArith, hm, h31] at ha
  simp only [h31, if_false] at h
  simp only [Ppc.execCore, hop, Ppc.fp63]
  split
  · rename_i r hr; exfalso; revert hn hr; generalize fld w 26 30 = j; intro hn hr; split at hr <;> simp_all
  generalize hk : fld w 21 30 = k at h ⊢
  split at h <;> (try simp at h) <;> (try subst h) <;> fpsimp

end Proof
