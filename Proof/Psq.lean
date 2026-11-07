import Proof.PsqLoad
import Proof.PsqStore

/-! Editable. `psq_l`, `psq_lu`, `psq_st`, `psq_stu` meet `TrOk`. -/

namespace Proof
open Spec Arm Impl Lemmas

theorem psqGuard_frame (t : State) :
    toPpc (execAll psqGuard t) = toPpc t ∧ (execAll psqGuard t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll psqGuard t).r (.reg x7) = t.r (.reg x7) ∧ (execAll psqGuard t).r (.reg x9) = t.r (.reg x9) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [psqGuard, lsl0]

theorem psq_exec (w : W) (t : Ppc.State) (hop : fld w 0 5 = 56 ∨ fld w 0 5 = 57 ∨ fld w 0 5 = 60 ∨ fld w 0 5 = 61) :
    Ppc.exec w t = if fld w 0 5 ≤ 57 then
        Ppc.psqLoad t (rD w) (rA w) (fld w 0 5 % 2 = 1) (psqEa w t) (fld w 16 16 = 1) (fld w 17 19)
      else Ppc.psqStore t (rD w) (rA w) (fld w 0 5 % 2 = 1) (psqEa w t) (fld w 16 16 = 1) (fld w 17 19) := by
  rcases hop with h | h | h | h <;> simp [Ppc.exec, h, psqEa, rD, rA]

theorem psq_ok (w : W) (hop : fld w 0 5 = 56 ∨ fld w 0 5 = 57 ∨ fld w 0 5 = 60 ∨ fld w 0 5 = 61) :
    TrOk w (psqOp w) := by
  have pre : ∀ s, toPpc (execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s) = toPpc s ∧
      (execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s).r (.reg x1) = psqEa w (toPpc s) ∧
      (execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s).r (.reg x7) = Ppc.gqr (toPpc s) (fld w 17 19) ∧
      (execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s).r (.reg x9) =
        psqTy (Ppc.gqr (toPpc s) (fld w 17 19)) (decide (fld w 0 5 ≤ 57)) ∧
      Cond.hs.holds (execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s) =
        (!isRam (psqEa w (toPpc s)) ||
          decide (Ppc.qsize (psqTy (Ppc.gqr (toPpc s) (fld w 17 19)) (decide (fld w 0 5 ≤ 57))).toNat = 0)) := by
    intro s
    unfold psqPre; rw [execAll_append]
    obtain ⟨r1, r7, r9, r8⟩ := psqAddr_regs w (decide (fld w 0 5 ≤ 57)) s
    have v := psqAddr_view w (decide (fld w 0 5 ≤ 57)) s
    obtain ⟨g0, g1, g7, g9⟩ := psqGuard_frame (execAll (psqAddr w (decide (fld w 0 5 ≤ 57))) s)
    have hs := psqGuard_hs (execAll (psqAddr w (decide (fld w 0 5 ≤ 57))) s) (by rw [r8]; split <;> simp)
    refine ⟨by rw [g0, v], by rw [g1, r1], by rw [g7, r7], by rw [g9, r9], ?_⟩
    rw [hs, r1, r8]; split <;> simp_all
  constructor
  · intro s; exact (pre s).1
  · intro c s hc hh
    simp only [psqOp, Option.some.injEq] at hc; subst hc
    simp only [psqOp] at hh
    rw [(pre s).2.2.2.2] at hh
    rw [psq_exec w _ hop]
    split
    · unfold Ppc.psqLoad
      by_cases hr : isRam (psqEa w (toPpc s)) = true
      · simp_all [psqTy]
      · simp [hr]
    · unfold Ppc.psqStore
      by_cases hr : isRam (psqEa w (toPpc s)) = true
      · simp_all [psqTy]
      · simp [hr]
  · intro s hg
    have hh := hg .hs (by simp [psqOp])
    obtain ⟨p0, p1, p7, p9, ph⟩ := pre s
    simp only [psqOp] at hh
    rw [ph] at hh
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hh
    obtain ⟨hr, hq⟩ := hh
    rw [psq_exec w _ hop]
    simp only [psqOp]
    have hl := psqTy_lt (Ppc.gqr (toPpc s) (fld w 17 19)) (decide (fld w 0 5 ≤ 57))
    generalize execAll (psqPre w (decide (fld w 0 5 ≤ 57))) s = t at p0 p1 p7 p9
    rw [← p0] at p1 p7 p9 hr hq hl ⊢
    generalize hg : Ppc.gqr (toPpc t) (fld w 17 19) = g at p7 p9 hq hl
    by_cases hL : fld w 0 5 ≤ 57
    · simp only [hL, decide_true, if_true, psqTy] at p9 hq hl ⊢
      rcases ty_cases _ hl hq with hn | hn | hn | hn | hn
      · exact loadBody0 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact loadBody4 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact loadBody5 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact loadBody6 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact loadBody7 w t g _ p1 p7 (p9.trans hn) hg hr hn
    · simp only [hL, decide_false, if_false, Bool.false_eq_true, psqTy] at p9 hq hl ⊢
      rcases ty_cases _ hl hq with hn | hn | hn | hn | hn
      · exact storeBody0 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact storeBody4 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact storeBody5 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact storeBody6 w t g _ p1 p7 (p9.trans hn) hg hr hn
      · exact storeBody7 w t g _ p1 p7 (p9.trans hn) hg hr hn

end Proof
