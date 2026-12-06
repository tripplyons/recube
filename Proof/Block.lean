import Proof.Block.Instruction

/-! Correctness of the sequence of instructions gathered into a block. -/
namespace Proof
open Spec Arm Impl

theorem gather_last_fetch (img : Image) (stop : W → Bool) (n : Nat) :
    ∀ (pc : W) (fpKnown : Bool) (ts : List (W × Tr)) (pref : List Item) (lastPC lw : W) (lt : Tr) (lfp : Bool),
    gather img stop n pc = some ts →
    splitItems pc fpKnown ts = some (pref, lastPC, lw, lt, lfp) →
    img.fetch lastPC = some lw ∧ translate lw = some lt := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [gather] at h
  | succ n ih =>
    intro pc fpKnown ts pref lastPC lw lt lfp hg hs
    simp only [gather] at hg
    cases hw : img.fetch pc with
    | none => simp [hw] at hg
    | some w =>
      cases ht : translate w with
      | none => simp [hw, ht] at hg
      | some t =>
        simp only [hw, ht] at hg
        by_cases hc : (chainableTr t && !stop (pc + 4)) = true
        · rw [if_pos hc] at hg
          cases hg' : gather img stop n (pc + 4) with
          | none =>
            simp only [hg', Option.some.injEq] at hg; subst hg
            simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨_, rfl, rfl, rfl, _⟩ := hs; exact ⟨hw, ht⟩
          | some ts' =>
            simp only [hg', Option.some.injEq] at hg; subst hg
            cases ts' with
            | nil =>
              simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨_, rfl, rfl, rfl, _⟩ := hs; exact ⟨hw, ht⟩
            | cons p r =>
              simp only [splitItems] at hs
              split at hs
              · simp at hs
              · rename_i rest lpc lw' lt' lfp' hs'
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hs
                exact ih (pc + 4) _ (p :: r) rest lpc lw' lt' lfp' hg' hs'
        · rw [if_neg hc] at hg
          simp only [Option.some.injEq] at hg; subst hg
          simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨_, rfl, rfl, rfl, _⟩ := hs; exact ⟨hw, ht⟩

theorem gather_prefix_ok (img : Image) (stop : W → Bool) (n : Nat) :
    ∀ (pc : W) (fpKnown : Bool) (ts : List (W × Tr)) (pref : List Item) (lastPC lw : W) (lt : Tr) (lfp : Bool) (s : State),
    gather img stop n pc = some ts →
    splitItems pc fpKnown ts = some (pref, lastPC, lw, lt, lfp) →
    (itemInstrs pref).all isData = true →
    (toPpc s).status = 0 →
    (fpKnown = true → (toPpc s).fpOn = true) →
    ∃ k, match execItems pref s with
         | .inr u => toPpc u = Ppc.run img k (toPpc (setCtx s slotPC pc))
         | .inl u =>
           toPpc (setCtx u slotPC lastPC) = Ppc.run img k (toPpc (setCtx s slotPC pc)) ∧
           (toPpc u).status = 0 ∧
           (lfp = true → (toPpc u).fpOn = true) := by
  induction n with
  | zero => intro pc _ _ _ _ _ _ _ _ h; simp [gather] at h
  | succ n ih =>
    intro pc fpKnown ts pref lastPC lw lt lfp s hg hs hd hst hfk
    simp only [gather] at hg
    cases hw : img.fetch pc with
    | none => simp [hw] at hg
    | some w =>
      cases ht : translate w with
      | none => simp [hw, ht] at hg
      | some t =>
        obtain ⟨hok, hf⟩ := translate_ok w t ht
        simp only [hw, ht] at hg
        by_cases hc : (chainableTr t && !stop (pc + 4)) = true
        · rw [if_pos hc] at hg
          cases hg' : gather img stop n (pc + 4) with
          | none =>
            simp only [hg', Option.some.injEq] at hg; subst hg
            simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
            exact ⟨0, rfl, hst, hfk⟩
          | some ts' =>
            simp only [hg', Option.some.injEq] at hg; subst hg
            cases ts' with
            | nil =>
              simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
              exact ⟨0, rfl, hst, hfk⟩
            | cons p r =>
              simp only [splitItems] at hs
              split at hs
              · simp at hs
              · rename_i rest lpc lw' lt' lfp' hs'
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
                simp only [itemInstrs_append, List.all_append, Bool.and_eq_true] at hd
                simp only [Bool.and_eq_true] at hc
                have hstep := stepChain_ok img pc w t fpKnown hok hf hw hc.1 s hst hfk hd.1
                rw [execItems_append]
                cases hx : execItems (trItems pc t false fpKnown) s with
                | inr u =>
                  rw [hx] at hstep
                  exact ⟨1, hstep⟩
                | inl u =>
                  rw [hx] at hstep
                  obtain ⟨h1, h2, h3⟩ := hstep
                  obtain ⟨k, hk⟩ := ih (pc + 4) _ (p :: r) rest lpc lw' lt' lfp' u hg' hs' hd.2 h2 h3
                  refine ⟨k + 1, ?_⟩
                  rw [run_succ]
                  have hst1 : Ppc.step img (toPpc (setCtx s slotPC pc)) = toPpc (setCtx u slotPC (pc + 4)) := by
                    simpa [Ppc.run] using h1.symm
                  rw [hst1]; exact hk
        · rw [if_neg hc] at hg
          simp only [Option.some.injEq] at hg; subst hg
          simp only [splitItems, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
          exact ⟨0, rfl, hst, hfk⟩

end Proof
