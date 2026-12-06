import Proof.Block.Base

/-! Correctness of a single instruction inside a block with shared floating-point checks. -/
namespace Proof
open Spec Arm Impl

/-- The last instruction of a block, after the MSR[FP] check. -/
theorem last0_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hw : img.fetch pc = some w)
    (s : State) (hst : (toPpc s).status = 0) (hfp : Ppc.usesFp w = true → (toPpc s).fpOn = true) :
    toPpc (outSt (execItems (trItems0 pc t true) s)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) := by
  rw [trItems_eq]
  simp only [↓reduceIte]
  rw [execItems_append, execItems_ops]
  simp only
  rw [guard_run]
  simp only [execAll_append, execAll_movi, execAll_cons, execAll_nil, exec_strC, Option.getD_some, r_w_same]
  generalize hy : setCtx (s.w (.reg x3) pc) slotPC pc = y
  have ey : toPpc y = toPpc (setCtx s slotPC pc) := by rw [← hy]; simp
  have hstep : Ppc.run img 1 (toPpc (setCtx s slotPC pc)) = Ppc.execCore w (toPpc y) := by
    simp only [Ppc.run]; rw [ey, step_eq img _ w (by simpa using hw) (by simpa using hst)]
    exact exec_core w _ (by rw [fpOn_setPC]; exact hfp)
  rw [hstep]
  cases hg : t.guard with
  | some c =>
    simp only
    by_cases hc : c.holds (execAll t.pre y) = true
    · simp only [hc, if_true, outSt, Sum.elim_inr, id, stub_toPpc, ht.view]
      rw [ht.stop c y hg hc, stop_eq]; rw [ey]; simp
    · simp only [hc, Bool.false_eq_true, if_false, execItems_ops, outSt, Sum.elim_inl, id]
      exact ht.go y (fun c' hc' => by rw [hg] at hc'; cases hc'; simpa using hc)
  | none =>
    simp only [execItems_ops, outSt, Sum.elim_inl, id]
    exact ht.go y (fun c' hc' => by rw [hg] at hc'; cases hc')

theorem run_succ (img : Image) (k : Nat) (x : Ppc.State) : Ppc.run img (k + 1) x = Ppc.run img k (Ppc.step img x) := rfl

@[simp] theorem movi_data (d : Reg) (v : W) : (movi d v).all isData = true := by
  unfold movi; dsimp only; repeat (first | split | simp [isData])

theorem fpCheck_view (s : State) : toPpc (execAll fpCheck s) = toPpc s := by
  simp [fpCheck]

theorem fpCheck_eq (s : State) : Cond.eq.holds (execAll fpCheck s) = !(toPpc s).fpOn := by
  have h := Lemmas.and_bit_eq_zero (s.ctx slotMSR) 13 (by omega)
  show Cond.eq.holds (execAll fpCheck s) = !(s.ctx 39).getLsbD 13
  simp [fpCheck] at h ⊢
  exact h

theorem fpCheck_data : fpCheck.all isData = true := by decide

theorem fpCheck_pcFree : fpCheck.all (fun i => !writesSlot slotPC i && !readsSlot slotPC i) = true := by decide

theorem fpCheck_setPC (s : State) (pc : W) :
    toPpc (setCtx (execAll fpCheck s) slotPC pc) = toPpc (setCtx s slotPC pc) := by
  rw [← execAll_setCtx_comm _ _ _ fpCheck_data fpCheck_pcFree, fpCheck_view]

/-- Running one chainable instruction without its final `advance` (after MSR[FP] check). -/
theorem stepChain0_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hw : img.fetch pc = some w)
    (hct : chainableTr t = true) (s : State) (hst : (toPpc s).status = 0)
    (hfp : Ppc.usesFp w = true → (toPpc s).fpOn = true)
    (hd : (itemInstrs (trItems0 pc t false)).all isData = true) :
    match execItems (trItems0 pc t false) s with
    | .inr u => toPpc u = Ppc.run img 1 (toPpc (setCtx s slotPC pc))
    | .inl u =>
      toPpc (setCtx u slotPC (pc + 4)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) ∧
      (toPpc u).status = 0 ∧
      (writesMSR t = false → (toPpc u).fpOn = (toPpc s).fpOn) := by
  simp only [chainableTr, Bool.and_eq_true] at hct
  obtain ⟨hsplit, hpf⟩ := chainable_split t.body hct.1
  obtain ⟨hpre1, hpre2⟩ := pcFree_parts t.pre hct.2
  obtain ⟨hb1, hb2⟩ := pcFree_parts _ hpf
  rw [trItems_eq] at hd ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hd ⊢
  simp only [itemInstrs_append, itemInstrs_ops, List.all_append, Bool.and_eq_true] at hd
  obtain ⟨hd1, -, hd3⟩ := hd
  rw [execItems_append, execItems_ops]
  simp only
  rw [guard_run]
  generalize hz : execAll t.pre s = z
  have hcomm : execAll t.pre (setCtx s slotPC pc) = setCtx z slotPC pc := by
    rw [← hz]; exact execAll_setCtx_comm _ _ _ hd1 hpre1 s
  have hstep : Ppc.run img 1 (toPpc (setCtx s slotPC pc)) = Ppc.execCore w (toPpc (setCtx s slotPC pc)) := by
    simp only [Ppc.run]
    exact (step_eq img _ w (by simpa using hw) (by simpa using hst)).trans
      (exec_core w _ (by rw [fpOn_setPC]; exact hfp))
  have cont : (∀ c, t.guard = some c → c.holds z = false) →
      match execItems (List.map Item.op (preOf t.body)) z with
      | .inr u => toPpc u = Ppc.run img 1 (toPpc (setCtx s slotPC pc))
      | .inl u =>
        toPpc (setCtx u slotPC (pc + 4)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) ∧
        (toPpc u).status = 0 ∧
        (writesMSR t = false → (toPpc u).fpOn = (toPpc s).fpOn) := by
    intro hg
    rw [execItems_ops]; simp only
    generalize hz' : execAll (preOf t.body) z = z'
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      have hgo := ht.go (setCtx s slotPC pc) (fun c hc => by rw [hcomm, holds_setCtx]; exact hg c hc)
      rw [← hgo, hcomm]
      conv => rhs; rw [hsplit]
      rw [execAll_append, execAll_setCtx_comm _ _ _ hd3 hb1, hz', advance_toPpc]
      simp
    · show z'.ctx 37 = 0
      rw [← hz', ← hz, execAll_ctx_keep _ slotStatus hd3 hb2, execAll_ctx_keep _ slotStatus hd1 hpre2]
      exact hst
    · intro hmsr
      simp only [writesMSR, List.any_append, Bool.or_eq_false_iff, List.any_eq_false] at hmsr
      have h1 : t.pre.all (fun i => !writesSlot slotMSR i) = true :=
        List.all_eq_true.mpr fun i hi => by simp [hmsr.1 i hi]
      have h2 : (preOf t.body).all (fun i => !writesSlot slotMSR i) = true :=
        List.all_eq_true.mpr fun i hi => by simp [hmsr.2 i hi]
      show (z'.ctx 39).getLsbD 13 = (s.ctx 39).getLsbD 13
      rw [← hz', ← hz, execAll_ctx_keep _ slotMSR hd3 h2, execAll_ctx_keep _ slotMSR hd1 h1]
  cases hg : t.guard with
  | none => exact cont (fun c hc => by rw [hg] at hc; cases hc)
  | some c =>
    simp only
    by_cases hc : c.holds z = true
    · simp only [hc, if_true, stub_toPpc, hstep]
      rw [ht.stop c (setCtx s slotPC pc) hg (by rw [hcomm, holds_setCtx]; exact hc), ← hz, ht.view]
      simp [Ppc.State.external]
    · simp only [hc, Bool.false_eq_true, if_false]
      exact cont (fun c' hc' => by rw [hg] at hc'; cases hc'; simpa using hc)

/-- Run the MSR[FP] check stage if needed, then `r`. -/
theorem fp_stage' (img : Image) (pc w : W) (t : Tr) (fpKnown : Bool) (hf : t.fp = Ppc.usesFp w)
    (hw : img.fetch pc = some w) (r : List Item) (s : State) (hst : (toPpc s).status = 0)
    (hfk : fpKnown = true → (toPpc s).fpOn = true)
    (P : State ⊕ State → Ppc.State → Prop)
    (hstop : ∀ u, toPpc u = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) → P (.inr u) (toPpc (setCtx s slotPC pc)))
    (ih : ∀ z : State, (toPpc z).status = 0 → (Ppc.usesFp w = true → (toPpc z).fpOn = true) →
      (fpKnown = true → (toPpc z).fpOn = true) →
      toPpc (setCtx z slotPC pc) = toPpc (setCtx s slotPC pc) →
      P (execItems r z) (toPpc (setCtx z slotPC pc))) :
    P (execItems (fpItems pc t fpKnown ++ r) s) (toPpc (setCtx s slotPC pc)) := by
  unfold fpItems
  by_cases hu : (t.fp && !fpKnown) = true
  · rw [if_pos hu, List.append_assoc, execItems_append, execItems_ops]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    simp only [List.cons_append, List.nil_append, execItems]
    by_cases hc : Cond.eq.holds (execAll fpCheck s) = true
    · rw [if_pos hc]
      apply hstop
      rw [fpCheck_eq] at hc
      simp only [stub_toPpc, fpCheck_view, Ppc.run]
      rw [step_eq img _ w (by simpa using hw) (by simpa using hst)]
      unfold Ppc.exec
      rw [fpOn_setPC, ← hf, hu.1, hc]
      simp [Ppc.State.external]
    · rw [if_neg hc]
      rw [fpCheck_eq] at hc
      have e := fpCheck_setPC s pc
      rw [← e]
      exact ih (execAll fpCheck s) (by rw [fpCheck_view]; exact hst)
        (fun _ => by rw [fpCheck_view]; simpa using hc)
        (fun h => by rw [hu.2] at h; cases h) e
  · rw [if_neg hu, List.nil_append]
    apply ih s hst
    · intro hwfp
      rw [← hf] at hwfp
      cases hfk' : fpKnown
      · simp [hwfp, hfk'] at hu
      · exact hfk hfk'
    · exact hfk
    · rfl

/-- The last instruction of a block (with `last = true` and hoisted `fpKnown`). -/
theorem last_ok (img : Image) (pc w : W) (t : Tr) (fpKnown : Bool) (ht : TrOk w t) (hf : t.fp = Ppc.usesFp w)
    (hw : img.fetch pc = some w) (s : State) (hst : (toPpc s).status = 0)
    (hfk : fpKnown = true → (toPpc s).fpOn = true) :
    toPpc (outSt (execItems (trItems pc t true fpKnown) s)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) := by
  unfold trItems
  exact fp_stage' img pc w t fpKnown hf hw (trItems0 pc t true) s hst hfk
    (fun res st => toPpc (outSt res) = Ppc.run img 1 st)
    (fun u hu => by simpa [outSt] using hu)
    (fun z hz hfp _ _ => last0_ok img pc w t ht hw z hz hfp)

/-- One chainable instruction (with `last = false` and hoisted `fpKnown`). -/
theorem stepChain_ok (img : Image) (pc w : W) (t : Tr) (fpKnown : Bool) (ht : TrOk w t) (hf : t.fp = Ppc.usesFp w)
    (hw : img.fetch pc = some w) (hct : chainableTr t = true) (s : State) (hst : (toPpc s).status = 0)
    (hfk : fpKnown = true → (toPpc s).fpOn = true)
    (hd : (itemInstrs (trItems pc t false fpKnown)).all isData = true) :
    match execItems (trItems pc t false fpKnown) s with
    | .inr u => toPpc u = Ppc.run img 1 (toPpc (setCtx s slotPC pc))
    | .inl u =>
      toPpc (setCtx u slotPC (pc + 4)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) ∧
      (toPpc u).status = 0 ∧
      (((fpKnown || t.fp) && !writesMSR t) = true → (toPpc u).fpOn = true) := by
  unfold trItems at hd ⊢
  rw [itemInstrs_append, List.all_append, Bool.and_eq_true] at hd
  exact fp_stage' img pc w t fpKnown hf hw (trItems0 pc t false) s hst hfk
    (fun res st => match res with
      | .inr u => toPpc u = Ppc.run img 1 st
      | .inl u => toPpc (setCtx u slotPC (pc + 4)) = Ppc.run img 1 st ∧
          (toPpc u).status = 0 ∧
          (((fpKnown || t.fp) && !writesMSR t) = true → (toPpc u).fpOn = true))
    (fun u hu => hu)
    (fun z hz hfp hfkz _ => by
      have h := stepChain0_ok img pc w t ht hw hct z hz hfp hd.2
      cases hx : execItems (trItems0 pc t false) z with
      | inr u => rw [hx] at h; exact h
      | inl u =>
        rw [hx] at h
        refine ⟨h.1, h.2.1, fun hnext => ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hnext
        rw [h.2.2 hnext.2]
        rcases hnext.1 with h1 | h2
        · exact hfkz h1
        · exact hfp (by rw [← hf]; exact h2))

end Proof
