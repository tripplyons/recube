import Proof.State

/-! What each AArch64 instruction form does to the state, as rewriting rules. -/
namespace Proof
open Spec Arm Impl Lemmas

/-! ## Helper functions -/

attribute [simp] LogOp.apply LogOp.setsFlags Shift.apply AShift.toShift CselOp.alt Cond.holds

@[simp] theorem awc_add (a b : W) : (addWithCarry a b false).1 = a + b := by
  rw [awc_fst]; simp
@[simp] theorem awc_sub (a b : W) : (addWithCarry a (~~~b) true).1 = a - b := by
  rw [awc_fst]; simp only [if_true]
  rw [← add_not_add_one]

@[simp] theorem fin_lit (n i : Nat) [NeZero n] :
    (no_index (@OfNat.ofNat (Fin n) i Fin.instOfNat) : Nat) = i % n := rfl

theorem awc_comm (a b : W) (c : Bool) : addWithCarry a b c = addWithCarry b a c := by
  simp only [addWithCarry, Nat.add_comm a.toNat b.toNat, Int.add_comm a.toInt b.toInt]

@[simp high] theorem addCarry_not_left (a b : W) (c : Bool) :
    Ppc.addCarry (~~~a) b c = ((addWithCarry b (~~~a) c).1, (addWithCarry b (~~~a) c).2.2.2.1) := by
  rw [awc_comm]; rfl

@[simp] theorem addCarry_eq (a b : W) (c : Bool) :
    Ppc.addCarry a b c = ((addWithCarry a b c).1, (addWithCarry a b c).2.2.2.1) := rfl
@[simp] theorem awc_not_fst (a b : W) : (addWithCarry (~~~a) b true).1 = b - a := by
  rw [awc_fst]; simp only [if_true]; rw [← add_not_add_one]; ac_rfl
theorem awc_c_comm (a b : W) (c : Bool) : (addWithCarry a b c).2.2.2.1 = (addWithCarry b a c).2.2.2.1 := by
  simp only [addWithCarry]; rw [Nat.add_comm a.toNat]
@[simp] theorem awc_not_c (a b : W) : (addWithCarry (~~~a) b true).2.2.2.1 = (addWithCarry b (~~~a) true).2.2.2.1 :=
  awc_c_comm _ _ _

section PpcFields
variable (t : Ppc.State) (i : Fin 32) (v : W)
@[simp] theorem setGpr_gpr : (t.setGpr i v).gpr = fun j => if j = i then v else t.gpr j := by cases t <;> rfl
@[simp] theorem setGpr_cr : (t.setGpr i v).cr = t.cr := by cases t <;> rfl
@[simp] theorem setGpr_xer : (t.setGpr i v).xer = t.xer := by cases t <;> rfl
@[simp] theorem setGpr_lr : (t.setGpr i v).lr = t.lr := by cases t <;> rfl
@[simp] theorem setGpr_ctr : (t.setGpr i v).ctr = t.ctr := by cases t <;> rfl
@[simp] theorem setGpr_pc : (t.setGpr i v).pc = t.pc := by cases t <;> rfl
@[simp] theorem setGpr_status : (t.setGpr i v).status = t.status := by cases t <;> rfl
@[simp] theorem setGpr_mem : (t.setGpr i v).mem = t.mem := by cases t <;> rfl
@[simp] theorem setGpr_ps0 : (t.setGpr i v).ps0 = t.ps0 := by cases t <;> rfl
@[simp] theorem setGpr_ps1 : (t.setGpr i v).ps1 = t.ps1 := by cases t <;> rfl
@[simp] theorem setGpr_fpscr : (t.setGpr i v).fpscr = t.fpscr := by cases t <;> rfl
@[simp] theorem setGpr_msr : (t.setGpr i v).msr = t.msr := by cases t <;> rfl
@[simp] theorem setGpr_sr : (t.setGpr i v).sr = t.sr := by cases t <;> rfl
@[simp] theorem setGpr_spr : (t.setGpr i v).spr = t.spr := by cases t <;> rfl
end PpcFields

@[simp] theorem setCa_norm (x : W) (c : Bool) :
    (if c = true then x ||| 536870912#32 else x &&& 3758096383#32) =
      x &&& 3758096383#32 ||| (if c = true then 1#32 else 0#32) <<< 29 := by
  have := setCa_eq x c
  exact this

@[simp] theorem setCtx_x (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).x = s.x := by cases s <;> rfl
@[simp] theorem setCtx_d (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).d = s.d := by cases s <;> rfl
@[simp] theorem setCtx_rx (s : State) (k : Fin 2048) (v : W) (e : RZ) : (setCtx s k v).rx e = s.rx e := by
  cases e <;> rfl
@[simp] theorem setCtx_rs (s : State) (k : Fin 2048) (v : W) (n : FReg) : (setCtx s k v).rs n = s.rs n := by
  cases s <;> rfl
@[simp] theorem setCtx_wd (s : State) (k : Fin 2048) (v : W) (d : FReg) (x : Fp.D) :
    setCtx (s.wd d x) k v = (setCtx s k v).wd d x := by cases s <;> rfl
@[simp] theorem setCtx_wx' (s : State) (k : Fin 2048) (v : W) (d : RZ) (x : BitVec 64) :
    setCtx (s.wx' d x) k v = (setCtx s k v).wx' d x := by cases d <;> cases s <;> rfl
@[simp] theorem setCtx_w (s : State) (k : Fin 2048) (v : W) (d : RZ) (x : W) :
    setCtx (s.w d x) k v = (setCtx s k v).w d x := by cases d <;> rfl
@[simp] theorem setCtx_wx (s : State) (k : Fin 2048) (v : W) (d : Reg) (x : BitVec 64) :
    setCtx (s.wx d x) k v = (setCtx s k v).wx d x := by cases s <;> rfl
@[simp] theorem setCtx_flags (s : State) (k : Fin 2048) (v : W) (n z c o : Bool) :
    setCtx (s.flags n z c o) k v = (setCtx s k v).flags n z c o := by cases s <;> rfl
@[simp] theorem setCtx_setCtx (s : State) (k : Fin 2048) (a b : W) : setCtx (setCtx s k a) k b = setCtx s k b := by
  simp only [setCtx]; congr 1; funext i; split <;> rfl

@[simp] theorem shr31' (v : W) : v >>> 31 = if v[31] then 1 else 0 := by
  have := shr31 v; simpa using this
@[simp] theorem sub28_mod (f : Nat) : (28 - 4 * f) % 32 = 28 - 4 * f := Nat.mod_eq_of_lt (by omega)

/-! ## One lemma per instruction form -/

section ExecLemmas
variable (s : State)

@[simp] theorem exec_movz (d : Reg) (imm : BitVec 16) (hw : Bool) :
    exec (.movz d imm hw) s = some (s.w (.reg d) (imm.setWidth 32 <<< (if hw then 16 else 0))) := by rw [exec]; try rfl
@[simp] theorem exec_movn (d : Reg) (imm : BitVec 16) (hw : Bool) :
    exec (.movn d imm hw) s = some (s.w (.reg d) (~~~(imm.setWidth 32 <<< (if hw then 16 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_movk (d : Reg) (imm : BitVec 16) (hw : Bool) :
    exec (.movk d imm hw) s = some (s.w (.reg d)
      ((s.r (.reg d) &&& ~~~((0xFFFF : W) <<< (if hw then 16 else 0))) ||| (imm.setWidth 32 <<< (if hw then 16 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_addImm (d n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.addImm d n imm sh) s = some (s.w (.reg d) (s.r (.reg n) + (imm.setWidth 32 <<< (if sh then 12 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_subImm (d n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.subImm d n imm sh) s = some (s.w (.reg d) (s.r (.reg n) - (imm.setWidth 32 <<< (if sh then 12 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_subsImm (d : RZ) (n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.subsImm d n imm sh) s =
      let p := addWithCarry (s.r (.reg n)) (~~~(imm.setWidth 32 <<< (if sh then 12 else 0))) true
      some ((s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by rw [exec]; try rfl
@[simp] theorem exec_addReg (fl : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32) :
    exec (.addReg fl d n m sh amt) s =
      let p := addWithCarry (s.r n) (sh.toShift.apply (s.r m) amt.val) false
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_subReg (fl : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32) :
    exec (.subReg fl d n m sh amt) s =
      let p := addWithCarry (s.r n) (~~~(sh.toShift.apply (s.r m) amt.val)) true
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_adc (fl : Bool) (d n m : RZ) :
    exec (.adc fl d n m) s =
      let p := addWithCarry (s.r n) (s.r m) s.c
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_sbc (fl : Bool) (d n m : RZ) :
    exec (.sbc fl d n m) s =
      let p := addWithCarry (s.r n) (~~~(s.r m)) s.c
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_log (op : LogOp) (d n m : RZ) (sh : Shift) (amt : Fin 32) :
    exec (.log op d n m sh amt) s =
      let r := op.apply (s.r n) (sh.apply (s.r m) amt.val)
      some (if op.setsFlags then (s.w d r).flags r.msb (decide (r = 0)) false false else s.w d r) := by rw [exec]; try rfl
@[simp] theorem exec_shiftv (sh : Shift) (d n m : RZ) :
    exec (.shiftv sh d n m) s = some (s.w d (sh.apply (s.r n) ((s.r m).toNat % 32))) := by rw [exec]; try rfl
@[simp] theorem exec_bf (op : BfOp) (d n : RZ) (immr imms : Fin 32) :
    exec (.bf op d n immr imms) s =
      let (wmask, tmask) := bfMasks immr.val imms.val
      let src := s.r n
      let dst : W := if op = .bfm then s.r d else 0
      let bot := (dst &&& ~~~wmask) ||| (src.rotateRight immr.val &&& wmask)
      let top : W := if op = .sbfm then (if src.getLsbD imms.val then BitVec.allOnes 32 else 0) else dst
      some (s.w d ((top &&& ~~~tmask) ||| (bot &&& tmask))) := by rw [exec]; try rfl
@[simp] theorem exec_extr (d n m : RZ) (lsb : Fin 32) :
    exec (.extr d n m lsb) s = some (s.w d (((s.r n ++ s.r m) >>> lsb.val).setWidth 32)) := by rw [exec]; try rfl
@[simp] theorem exec_csel (op : CselOp) (d n m : RZ) (c : Cond) :
    exec (.csel op d n m c) s = some (s.w d (if c.holds s then s.r n else op.alt (s.r m))) := by rw [exec]; try rfl
@[simp] theorem exec_madd (d n m a : RZ) : exec (.madd d n m a) s = some (s.w d (s.r a + s.r n * s.r m)) := by rw [exec]; try rfl
@[simp] theorem exec_smull (d : Reg) (n m : RZ) :
    exec (.smull d n m) s = some (s.wx d (BitVec.ofInt 64 ((s.r n).toInt * (s.r m).toInt))) := by rw [exec]; try rfl
@[simp] theorem exec_umull (d : Reg) (n m : RZ) :
    exec (.umull d n m) s = some (s.wx d (BitVec.ofNat 64 ((s.r n).toNat * (s.r m).toNat))) := by rw [exec]; try rfl
@[simp] theorem exec_lsr64 (d n : Reg) (amt : Fin 64) :
    exec (.lsr64 d n amt) s = some (s.wx d (s.x n.idx >>> amt.val)) := by rw [exec]; try rfl
@[simp] theorem exec_udiv (d n m : RZ) :
    exec (.udiv d n m) s = some (s.w d (if s.r m = 0 then 0 else s.r n / s.r m)) := by rw [exec]; try rfl
@[simp] theorem exec_sdiv (d n m : RZ) :
    exec (.sdiv d n m) s =
      some (s.w d (if s.r m = 0 then 0 else BitVec.ofInt 32 ((s.r n).toInt.tdiv (s.r m).toInt))) := by rw [exec]; try rfl
@[simp] theorem exec_clz (d n : RZ) :
    exec (.clz d n) s = some (s.w d (if s.r n = 0 then 32 else BitVec.ofNat 32 (31 - Nat.log2 (s.r n).toNat))) := by rw [exec]; try rfl
@[simp] theorem exec_rev (d n : RZ) : exec (.rev d n) s = some (s.w d (bswap32 (s.r n))) := by rw [exec]; try rfl
@[simp] theorem exec_ldrG (sz : Size) (d a : Reg) :
    exec (.ldrG sz d a) s = some (s.w (.reg d) (loadLE sz s.mem (s.r (.reg a)))) := by rw [exec]; try rfl
@[simp] theorem exec_strG (sz : Size) (src : RZ) (a : Reg) :
    exec (.strG sz src a) s = some (setMem s (storeLE sz s.mem (s.r (.reg a)) (s.r src))) := by rw [exec]; try rfl
@[simp] theorem exec_ldrC (d : Reg) (k : Fin 2048) : exec (.ldrC d k) s = some (s.w (.reg d) (s.ctx k)) := by rw [exec]; try rfl
@[simp] theorem exec_strC (src : RZ) (k : Fin 2048) : exec (.strC src k) s = some (setCtx s k (s.r src)) := by rw [exec]; try rfl

end ExecLemmas

@[simp] theorem setCtx_ctx_r (s : State) (m : Mem) (d : RZ) : ({ s with mem := m } : State).r d = s.r d := by
  cases d <;> rfl
@[simp] theorem mem_ctx (s : State) (m : Mem) : ({ s with mem := m } : State).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem mem_mem (s : State) (m : Mem) : ({ s with mem := m } : State).mem = m := by cases s <;> rfl

private theorem bv32_cases {P : Nat → Prop} (h : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 → P i) :
    ∀ i < 32, P i := fun i hi => h i (by omega)

@[simp] theorem execAll_movi (d : Reg) (v : W) (s : State) : execAll (movi d v) s = s.w (.reg d) v := by
  have hv := v.isLt
  have hz16 : (0 : BitVec 16).toNat = 0 := rfl
  have hf16 : (0xFFFF : BitVec 16).toNat = 65535 := rfl
  unfold movi; dsimp only
  by_cases h1 : v.extractLsb' 16 16 = 0
  · rw [if_pos h1]
    have ht := congrArg BitVec.toNat h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hz16] at ht
    simp only [execAll_cons, execAll_nil, exec_movz, Option.getD_some, Bool.false_eq_true, if_false]
    apply congrArg (s.w (.reg d)); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_zero]
    omega
  · rw [if_neg h1]
    by_cases h2 : v.extractLsb' 0 16 = 0
    · rw [if_pos h2]
      have ht := congrArg BitVec.toNat h2
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hz16] at ht
      simp only [execAll_cons, execAll_nil, exec_movz, Option.getD_some, if_true]
      apply congrArg (s.w (.reg d)); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    · rw [if_neg h2]
      by_cases h3 : v.extractLsb' 16 16 = 0xFFFF
      · rw [if_pos h3]
        have ht := congrArg BitVec.toNat h3
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hf16] at ht
        simp only [execAll_cons, execAll_nil, exec_movn, Option.getD_some, Bool.false_eq_true, if_false]
        apply congrArg (s.w (.reg d)); apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_not, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_not,
          BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_zero]
        omega
      · rw [if_neg h3]
        by_cases h4 : v.extractLsb' 0 16 = 0xFFFF
        · rw [if_pos h4]
          have ht := congrArg BitVec.toNat h4
          simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hf16] at ht
          simp only [execAll_cons, execAll_nil, exec_movn, Option.getD_some, if_true]
          apply congrArg (s.w (.reg d)); apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_not, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_not,
            BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          omega
        · rw [if_neg h4]
          simp only [execAll_cons, execAll_nil, exec_movz, exec_movk, Option.getD_some, r_w_same, w_w]
          apply congrArg (s.w (.reg d)); apply BitVec.eq_of_getLsbD_eq; apply bv32_cases
          rintro i (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp

private theorem imm12_eq (v : W) (hv : v.toNat < 4096) : (v.extractLsb' 0 12).setWidth 32 <<< 0 = v := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hv]; omega

private theorem imm12_sh_eq (v : W) (h1 : v.toNat % 4096 = 0) (h2 : v.toNat < 4096 * 4096) :
    (v.extractLsb' 12 12).setWidth 32 <<< 12 = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

@[simp] theorem execAll_addConst_toPpc (d n tmp : Reg) (v : W) (s : State) :
    toPpc (execAll (addConst d n tmp v) s) = toPpc s := by
  unfold addConst
  repeat (first | split | simp [lsl0])

@[simp] theorem execAll_addConst_ctx (d n tmp : Reg) (v : W) (s : State) :
    (execAll (addConst d n tmp v) s).ctx = s.ctx := by
  unfold addConst
  repeat (first | split | simp [lsl0])

@[simp] theorem execAll_addConst_mem (d n tmp : Reg) (v : W) (s : State) :
    (execAll (addConst d n tmp v) s).mem = s.mem := by
  unfold addConst
  repeat (first | split | simp [lsl0])

@[simp] theorem execAll_addConst_r (d n tmp : Reg) (v : W) (s : State) (hnt : tmp.idx.val ≠ n.idx.val) :
    (execAll (addConst d n tmp v) s).r (.reg d) = s.r (.reg n) + v := by
  unfold addConst
  split
  · rename_i h0; subst h0; split <;> (try rename_i he; subst he) <;> simp [lsl0]
  · split
    · rename_i h1; simp [imm12_eq v h1]
    · split
      · rename_i _ h2; simp [imm12_eq (-v) h2]
      · split
        · rename_i _ _ h3; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          simp [imm12_sh_eq v h3.1 h3.2]
        · split
          · rename_i _ _ _ h4; simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
            simp [imm12_sh_eq (-v) h4.1 h4.2]
          · simp [hnt]

end Proof
