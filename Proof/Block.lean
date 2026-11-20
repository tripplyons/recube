import Proof.Block.Base

/-! A block simulates its guest instructions in order. -/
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

theorem gather_ne_nil (img : Image) (stop : W → Bool) (n : Nat) (pc : W) (ts : List Tr)
    (h : gather img stop n pc = some ts) : ts ≠ [] := by
  cases n with
  | zero => simp [gather] at h
  | succ n =>
    simp only [gather] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h
    · split at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp
    · simp only [Option.some.injEq] at h; subst h; simp

theorem blockItems_cons (pc : W) (t : Tr) (ts : List Tr) (h : ts ≠ []) :
    blockItems pc (t :: ts) = trItems pc t false ++ blockItems (pc + 4) ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem stub_data (pc : W) (t : Tr) : (itemInstrs (guardItems pc t)).all isData = true := by
  unfold guardItems; split <;> simp [itemInstrs, stub, movi, isData]

/-- A guest instruction that is not the last of its block, after the MSR[FP] check. -/
theorem cont0_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hw : img.fetch pc = some w)
    (hct : chainableTr t = true) (rest : List Item) (s : State) (hst : (toPpc s).status = 0)
    (hfp : Ppc.usesFp w = true → (toPpc s).fpOn = true)
    (hd : (itemInstrs (trItems0 pc t false ++ rest)).all isData = true)
    (ih : ∀ z : State, (toPpc z).status = 0 → (itemInstrs rest).all isData = true →
      ∃ k, toPpc (outSt (execItems rest z)) = Ppc.run img k (toPpc (setCtx z slotPC (pc + 4)))) :
    ∃ k, toPpc (outSt (execItems (trItems0 pc t false ++ rest) s)) =
      Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  simp only [chainableTr, Bool.and_eq_true] at hct
  obtain ⟨hsplit, hpf⟩ := chainable_split t.body hct.1
  obtain ⟨hpre1, hpre2⟩ := pcFree_parts t.pre hct.2
  obtain ⟨hb1, hb2⟩ := pcFree_parts _ hpf
  rw [trItems_eq] at hd ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc] at hd ⊢
  simp only [itemInstrs_append, itemInstrs_ops, List.all_append, Bool.and_eq_true] at hd
  obtain ⟨hd1, -, hd3, hd4⟩ := hd
  rw [execItems_append, execItems_ops]
  simp only
  rw [guard_run]
  generalize hz : execAll t.pre s = z
  have hcomm : execAll t.pre (setCtx s slotPC pc) = setCtx z slotPC pc := by
    rw [← hz]; exact execAll_setCtx_comm _ _ _ hd1 hpre1 s
  have hstep : Ppc.step img (toPpc (setCtx s slotPC pc)) = Ppc.execCore w (toPpc (setCtx s slotPC pc)) :=
    (step_eq img _ w (by simpa using hw) (by simpa using hst)).trans
      (exec_core w _ (by rw [fpOn_setPC]; exact hfp))
  have cont : (∀ c, t.guard = some c → c.holds z = false) →
      ∃ k, toPpc (outSt (execItems (List.map Item.op (preOf t.body) ++ rest) z)) =
        Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
    intro hg
    rw [execItems_append, execItems_ops]
    simp only
    generalize hz' : execAll (preOf t.body) z = z'
    have hs' : (toPpc z').status = 0 := by
      show z'.ctx 37 = 0
      rw [← hz', ← hz, execAll_ctx_keep _ slotStatus hd3 hb2, execAll_ctx_keep _ slotStatus hd1 hpre2]
      exact hst
    obtain ⟨k, hk⟩ := ih z' hs' hd4
    refine ⟨k + 1, ?_⟩
    rw [hk, run_succ, hstep]
    congr 1
    have hgo := ht.go (setCtx s slotPC pc) (fun c hc => by rw [hcomm, holds_setCtx]; exact hg c hc)
    rw [← hgo, hcomm]
    conv => rhs; rw [hsplit]
    rw [execAll_append, execAll_setCtx_comm _ _ _ hd3 hb1, hz', advance_toPpc]
    simp
  cases hg : t.guard with
  | none => exact cont (fun c hc => by rw [hg] at hc; cases hc)
  | some c =>
    simp only
    by_cases hc : c.holds z = true
    · simp only [hc, if_true, outSt, Sum.elim_inr, id, stub_toPpc]
      refine ⟨1, ?_⟩
      simp only [Ppc.run, hstep]
      rw [ht.stop c (setCtx s slotPC pc) hg (by rw [hcomm, holds_setCtx]; exact hc), ← hz, ht.view]
      simp [Ppc.State.external]
    · simp only [hc, Bool.false_eq_true, if_false]
      exact cont (fun c' hc' => by rw [hg] at hc'; cases hc'; simpa using hc)

/-! ## The MSR[FP] check -/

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

theorem fpItems_data (pc : W) (t : Tr) : (itemInstrs (fpItems pc t)).all isData = true := by
  unfold fpItems; split <;> simp [itemInstrs, stub, movi, isData, fpCheck]

/-- Items that start with the MSR[FP] check of a floating-point instruction. If the
check stops, the guest instruction is `external`; otherwise the rest runs with
MSR[FP] known. -/
theorem fp_stage (img : Image) (pc w : W) (t : Tr) (hf : t.fp = Ppc.usesFp w) (hw : img.fetch pc = some w)
    (r : List Item) (s : State) (hst : (toPpc s).status = 0)
    (ih : ∀ z : State, (toPpc z).status = 0 → (Ppc.usesFp w = true → (toPpc z).fpOn = true) →
      ∃ k, toPpc (outSt (execItems r z)) = Ppc.run img k (toPpc (setCtx z slotPC pc))) :
    ∃ k, toPpc (outSt (execItems (fpItems pc t ++ r) s)) = Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  unfold fpItems
  by_cases hu : Ppc.usesFp w = true
  · rw [hf, if_pos hu, List.append_assoc, execItems_append, execItems_ops]
    simp only [List.cons_append, List.nil_append, execItems]
    by_cases hc : Cond.eq.holds (execAll fpCheck s) = true
    · rw [if_pos hc]
      refine ⟨1, ?_⟩
      rw [fpCheck_eq] at hc
      simp only [outSt, Sum.elim_inr, id, stub_toPpc, fpCheck_view, Ppc.run]
      rw [step_eq img _ w (by simpa using hw) (by simpa using hst)]
      unfold Ppc.exec
      rw [fpOn_setPC]
      simp only [hu, hc, Bool.and_self, if_true]
      simp [Ppc.State.external]
    · rw [if_neg hc]
      rw [fpCheck_eq] at hc
      obtain ⟨k, hk⟩ := ih (execAll fpCheck s) (by rw [fpCheck_view]; exact hst)
        (fun _ => by rw [fpCheck_view]; simpa using hc)
      exact ⟨k, by rw [hk, fpCheck_setPC]⟩
  · rw [hf, if_neg hu, List.nil_append]
    exact ih s hst (fun h => absurd h hu)

/-- The last instruction of a block. -/
theorem last_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hf : t.fp = Ppc.usesFp w)
    (hw : img.fetch pc = some w) (s : State) (hst : (toPpc s).status = 0) :
    ∃ k, toPpc (outSt (execItems (trItems pc t true) s)) = Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  unfold trItems
  exact fp_stage img pc w t hf hw _ s hst (fun z hz hfp => ⟨1, last0_ok img pc w t ht hw z hz hfp⟩)

/-- A guest instruction that is not the last of its block. -/
theorem cont_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hf : t.fp = Ppc.usesFp w)
    (hw : img.fetch pc = some w)
    (hct : chainableTr t = true) (rest : List Item) (s : State) (hst : (toPpc s).status = 0)
    (hd : (itemInstrs (trItems pc t false ++ rest)).all isData = true)
    (ih : ∀ z : State, (toPpc z).status = 0 → (itemInstrs rest).all isData = true →
      ∃ k, toPpc (outSt (execItems rest z)) = Ppc.run img k (toPpc (setCtx z slotPC (pc + 4)))) :
    ∃ k, toPpc (outSt (execItems (trItems pc t false ++ rest) s)) =
      Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  unfold trItems at hd ⊢
  rw [List.append_assoc] at hd ⊢
  have hd0 : (itemInstrs (trItems0 pc t false ++ rest)).all isData = true := by
    rw [itemInstrs_append, List.all_append, Bool.and_eq_true] at hd; exact hd.2
  exact fp_stage img pc w t hf hw _ s hst
    (fun z hz hfp => cont0_ok img pc w t ht hw hct rest z hz hfp hd0 ih)

theorem gather_ok (img : Image) (stop : W → Bool) (n : Nat) : ∀ (pc : W) (ts : List Tr) (s : State),
    gather img stop n pc = some ts → (itemInstrs (blockItems pc ts)).all isData = true → (toPpc s).status = 0 →
    ∃ k, toPpc (outSt (execItems (blockItems pc ts) s)) = Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  induction n with
  | zero => intro pc ts s h; simp [gather] at h
  | succ n ih =>
    intro pc ts s h hd hst
    simp only [gather] at h
    cases hw : img.fetch pc with
    | none => simp [hw] at h
    | some w =>
      cases ht : translate w with
      | none => simp [hw, ht] at h
      | some t =>
        obtain ⟨hok, hf⟩ := translate_ok w t ht
        simp only [hw, ht] at h
        have single : ts = [t] → ∃ k, toPpc (outSt (execItems (blockItems pc ts) s)) =
            Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
          intro e; subst e; exact last_ok img pc w t hok hf hw s hst
        by_cases hc : (chainableTr t && !stop (pc + 4)) = true
        · rw [if_pos hc] at h
          cases hg : gather img stop n (pc + 4) with
          | none => simp only [hg, Option.some.injEq] at h; exact single h.symm
          | some ts' =>
            simp only [hg, Option.some.injEq] at h
            subst h
            rw [blockItems_cons _ _ _ (gather_ne_nil _ _ _ _ _ hg)] at hd ⊢
            simp only [Bool.and_eq_true] at hc
            exact cont_ok img pc w t hok hf hw hc.1 _ s hst hd (fun z hz hdz => ih (pc + 4) ts' z hg hdz hz)
        · rw [if_neg hc] at h
          simp only [Option.some.injEq] at h
          exact single h.symm

end Proof
