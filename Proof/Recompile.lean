import Proof.Recompile.Block

/-! Chaining blocks preserves the guest state. -/
namespace Proof
open Spec Arm Impl

theorem chain_ok (img : Image) : ∀ n j b s t, (recompile img).blocks[j]? = some b →
    (toPpc s).status = 0 → RunN (recompile img) n j 0 s t →
    ∃ k, toPpc t = Ppc.run img k (toPpc (setCtx s slotPC b.entry)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro j b s t hb hst h
  obtain ⟨stop, len, ts, rb, hg, hs, hdP, hdT, hdF, rfl⟩ := block_facts img j b hb
  obtain ⟨hw, ht⟩ := gather_last_fetch img stop len rb.entry false ts rb.pref rb.lastPC rb.lastWord rb.lastTr rb.lastFp hg hs
  let es := ((rawBlocks img).map RawBlock.entry).toArray
  let idx := entryIndex es
  change ∃ k, toPpc t = Ppc.run img k (toPpc (setCtx s slotPC rb.entry))
  have hrun_split : ∀ (tailIt : List Item) (ending : Ending),
      lowerBlock img es idx rb = (rb.pref ++ tailIt, ending) →
      ∃ k, match execItems rb.pref s with
        | .inr u => toPpc t = Ppc.run img k (toPpc (setCtx s slotPC rb.entry))
        | .inl u => ∃ m ≤ n,
          toPpc (setCtx u slotPC rb.lastPC) = Ppc.run img k (toPpc (setCtx s slotPC rb.entry)) ∧
          (toPpc u).status = 0 ∧ (rb.lastFp = true → (toPpc u).fpOn = true) ∧
          RunN (recompile img) m j (compile 0 rb.pref).length u t ∧
          (∀ d, (recompile img).fetch j ((compile 0 rb.pref).length + d) =
            (compile (compile 0 rb.pref).length tailIt ++
              compileEnding ((compile 0 rb.pref).length + (compile (compile 0 rb.pref).length tailIt).length) ending)[d]?) := by
    intro tailIt ending hlb
    have hfc : ∀ d < (compile 0 rb.pref).length, (recompile img).fetch j (0 + d) = (compile 0 rb.pref)[d]? := by
      intro d hdl
      simp only [Program.fetch, hb, mkBlock]
      rw [hlb]; simp only [compile_append, Nat.zero_add, Option.bind_eq_bind, Option.bind_some,
        List.getElem?_toArray, List.append_assoc]
      rw [List.getElem?_append_left hdl]
    have hr := runN_items (recompile img) j rb.pref 0 n s t hfc hdP h
    obtain ⟨k, hk⟩ := gather_prefix_ok img stop len rb.entry false ts rb.pref rb.lastPC rb.lastWord rb.lastTr rb.lastFp s
      hg hs hdP hst (by simp)
    refine ⟨k, ?_⟩
    cases hx : execItems rb.pref s with
    | inr u => rw [hx] at hr hk; rw [hr, hk]
    | inl u =>
      rw [hx] at hr hk
      obtain ⟨m, hm, h'⟩ := hr
      refine ⟨m, hm, hk.1, hk.2.1, hk.2.2, by simpa using h', fun d => ?_⟩
      simp only [Program.fetch, hb, mkBlock]
      rw [hlb]; simp only [compile_append, Option.bind_eq_bind, Option.bind_some,
        List.getElem?_toArray, List.append_assoc, Nat.zero_add]
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [Nat.add_comm]
  have finish : ∀ (k m : Nat) (u : State), m ≤ n →
      toPpc (setCtx u slotPC rb.lastPC) = Ppc.run img k (toPpc (setCtx s slotPC rb.entry)) →
      EndResult (recompile img) m (Ppc.run img 1 (toPpc (setCtx u slotPC rb.lastPC))) t →
      ∃ k', toPpc t = Ppc.run img k' (toPpc (setCtx s slotPC rb.entry)) := by
    intro k m u hm hu hres
    rcases hres with h1 | ⟨m', hm', j', b', s', hb', hst', hs', h''⟩
    · exact ⟨k + 1, by rw [run_add, ← hu, h1]⟩
    · obtain ⟨k', hk'⟩ := ih m' (by omega) j' b' s' t hb' hst' h''
      exact ⟨(k + 1) + k', by rw [run_add, run_add, ← hu, ← hs', hk']⟩
  have doFallback : ∀ (hlb : lowerBlock img es idx rb =
      (rb.pref ++ trItems rb.lastPC rb.lastTr true rb.lastFp, .general (jumps img es idx rb.lastPC))),
      ∃ k', toPpc t = Ppc.run img k' (toPpc (setCtx s slotPC rb.entry)) := by
    intro hlb
    obtain ⟨k, hsp⟩ := hrun_split _ _ hlb
    cases hx : execItems rb.pref s with
    | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
    | inl u =>
      rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, hfpu, h', hcode⟩ := hsp
      exact finish k m u hm hu (fallback_ok img j _ m rb _ u t hw ht (jumps_good img idx rb.lastPC) hdT hstu hfpu hcode h')
  cases hlb : lowerBlock img es idx rb with
  | mk items ending =>
    have hlb' := hlb
    unfold lowerBlock at hlb'
    dsimp only at hlb'
    split at hlb'
    · rename_i hch
      split at hlb'
      · rename_i jF hlf
        simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
        obtain ⟨k, hsp⟩ := hrun_split _ _ hlb
        cases hx : execItems rb.pref s with
        | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
        | inl u =>
          rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, hfpu, h', hcode⟩ := hsp
          obtain ⟨hok, hf⟩ := translate_ok rb.lastWord rb.lastTr ht
          let lastIt := trItems rb.lastPC rb.lastTr false rb.lastFp
          have hr := runN_items (recompile img) j lastIt _ m u t (fun d hdl => by
            rw [hcode d, List.getElem?_append_left hdl]) hdF h'
          have hstep := stepChain_ok img rb.lastPC rb.lastWord rb.lastTr rb.lastFp hok hf hw hch u hstu hfpu hdF
          cases hx2 : execItems lastIt u with
          | inr v => rw [hx2] at hr hstep; exact ⟨k + 1, by rw [run_add, ← hu, hr, hstep]⟩
          | inl v =>
            rw [hx2] at hr hstep
            obtain ⟨m2, hm2, h2⟩ := hr
            obtain ⟨bF, hbF, heF⟩ := lookupTarget_good img idx (rb.lastPC + 4) jF hlf
            have hft : ∀ d, (recompile img).fetch j ((compile 0 rb.pref).length + (compile (compile 0 rb.pref).length lastIt).length + d) =
                (compileEnding ((compile 0 rb.pref).length + (compile (compile 0 rb.pref).length lastIt).length) (.directJump (rb.lastPC + 4) jF))[d]? := fun d => by
              rw [Nat.add_assoc, hcode ((compile _ lastIt).length + d), List.getElem?_append_right (Nat.le_add_right _ _)]
              simp; rfl
            have hdj := directJump_ok (recompile img) j _ jF m2 (rb.lastPC + 4) bF v t hbF heF hstep.2.1 hft h2
            rw [hstep.1] at hdj
            exact finish k m2 u (by omega) hu hdj
      · simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'; exact doFallback hlb
    · split at hlb'
      · rename_i h18
        split at hlb'
        · rename_i jT hlt
          simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
          obtain ⟨k, hsp⟩ := hrun_split [] _ (by simpa using hlb)
          cases hx : execItems rb.pref s with
          | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
          | inl u =>
            rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, _, h', hcode⟩ := hsp
            obtain ⟨bT, hbT, heT⟩ := lookupTarget_good img idx _ jT hlt
            simp only [compile, List.nil_append, List.length_nil, Nat.add_zero] at hcode
            have hbu := branchUncond_ok (recompile img) j _ jT m rb.lastPC _ _ bT u t hbT heT hstu hcode h'
            have hst1 := ppc_step_op18 img u rb.lastPC rb.lastWord hw hstu h18
            exact finish k m u hm hu (by rw [hst1]; exact hbu)
        · simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'; exact doFallback hlb
      · split at hlb'
        · rename_i h16
          split at hlb'
          · rename_i jT jF hlt hlf
            split at hlb'
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
              obtain ⟨k, hsp⟩ := hrun_split [] _ (by simpa using hlb)
              cases hx : execItems rb.pref s with
              | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
              | inl u =>
                rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, _, h', hcode⟩ := hsp
                obtain ⟨bT, hbT, heT⟩ := lookupTarget_good img idx _ jT hlt
                simp only [compile, List.nil_append, List.length_nil, Nat.add_zero] at hcode
                have hbu := branchUncond_ok (recompile img) j _ jT m rb.lastPC _ _ bT u t hbT heT hstu hcode h'
                have hst1 := ppc_step_op16 img u rb.lastPC rb.lastWord hw hstu h16
                refine finish k m u hm hu ?_
                rw [hst1]
                by_cases h31 : fld rb.lastWord 31 31 = 1 <;>
                  simpa [Ppc.branchCond, hcond.1, hcond.2, h31] using hbu
            · split at hlb'
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
                obtain ⟨k, hsp⟩ := hrun_split [] _ (by simpa using hlb)
                cases hx : execItems rb.pref s with
                | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
                | inl u =>
                  rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, _, h', hcode⟩ := hsp
                  obtain ⟨bT, hbT, heT⟩ := lookupTarget_good img idx _ jT hlt
                  obtain ⟨bF, hbF, heF⟩ := lookupTarget_good img idx _ jF hlf
                  simp only [compile, List.nil_append, List.length_nil, Nat.add_zero] at hcode
                  have hcr := branchCr_ok (recompile img) j _ jT jF m rb.lastPC _ _
                    (Fin.ofNat 32 (31 - fld rb.lastWord 11 15)) (decide (fld rb.lastWord 6 10 &&& 8 = 0))
                    bT bF u t hbT heT hbF heF hstu hcode h'
                  have hst1 := ppc_step_op16 img u rb.lastPC rb.lastWord hw hstu h16
                  have hbi : (Fin.ofNat 32 (31 - fld rb.lastWord 11 15)).val = 31 - fld rb.lastWord 11 15 :=
                    Nat.mod_eq_of_lt (by omega)
                  refine finish k m u hm hu ?_
                  rw [hst1]; dsimp only at hcr ⊢; rw [hbi] at hcr
                  by_cases h8 : fld rb.lastWord 6 10 &&& 8 = 0 <;> by_cases h31 : fld rb.lastWord 31 31 = 1 <;>
                    cases hbit : (toPpc u).cr.getLsbD (31 - fld rb.lastWord 11 15) <;>
                    simpa [Ppc.branchCond, Ppc.crBit, hcond.1, hcond.2, h8, h31, hbit] using hcr
              · split at hlb'
                · rename_i hcond
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
                  obtain ⟨k, hsp⟩ := hrun_split [] _ (by simpa using hlb)
                  cases hx : execItems rb.pref s with
                  | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
                  | inl u =>
                    rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, _, h', hcode⟩ := hsp
                    obtain ⟨bT, hbT, heT⟩ := lookupTarget_good img idx _ jT hlt
                    obtain ⟨bF, hbF, heF⟩ := lookupTarget_good img idx _ jF hlf
                    simp only [compile, List.nil_append, List.length_nil, Nat.add_zero] at hcode
                    have hctr := branchCtr_ok (recompile img) j _ jT jF m rb.lastPC _ _
                      (!decide (fld rb.lastWord 6 10 &&& 2 = 0)) bT bF u t hbT heT hbF heF hstu hcode h'
                    have hst1 := ppc_step_op16 img u rb.lastPC rb.lastWord hw hstu h16
                    refine finish k m u hm hu ?_
                    rw [hst1]; dsimp only at hctr ⊢
                    by_cases h2 : fld rb.lastWord 6 10 &&& 2 = 0 <;> by_cases h31 : fld rb.lastWord 31 31 = 1 <;>
                      by_cases hc : (toPpc u).ctr - 1#32 = 0#32 <;>
                      simpa [Ppc.branchCond, hcond.1, hcond.2, h2, h31, hc] using hctr
                · simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'; exact doFallback hlb
          · simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'; exact doFallback hlb
        · split at hlb'
          · rename_i h19
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h19
            simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'
            obtain ⟨k, hsp⟩ := hrun_split [] _ (by simpa using hlb)
            cases hx : execItems rb.pref s with
            | inr u => rw [hx] at hsp; exact ⟨k, hsp⟩
            | inl u =>
              rw [hx] at hsp; obtain ⟨m, hm, hu, hstu, _, h', hcode⟩ := hsp
              simp only [compile, List.nil_append, List.length_nil, Nat.add_zero] at hcode
              have hind := indirectReg_ok (recompile img) j _ m _ u t hcode h'
              rw [← ppc_step_op19_ind img u rb.lastPC rb.lastWord hw hstu h19.1.1.1.1 h19.1.1.1.2 h19.1.1.2 h19.1.2 h19.2] at hind
              exact finish k m u hm hu hind
          · simp only [Prod.mk.injEq] at hlb'; obtain ⟨rfl, rfl⟩ := hlb'; exact doFallback hlb

theorem recompile_correct : RecompCorrect recompile := by
  intro img j b hb s t hpc hst hr
  obtain ⟨n, h⟩ := run_runN hr
  have e0 : toPpc (setCtx s slotPC b.entry) = toPpc s := by
    rw [← hpc]; show toPpc (setCtx s slotPC (s.ctx slotPC)) = _; rw [setCtx_self]
  obtain ⟨k, hk⟩ := chain_ok img n j b s t hb hst h
  exact ⟨k, by rwa [e0] at hk⟩

end Proof
