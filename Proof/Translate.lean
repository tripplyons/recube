import Proof.Psq

/-! Every translation meets `TrOk`. -/

namespace Proof
open Spec Arm Impl Lemmas

theorem memOp_ok (w : W) (t : Tr) (h : memOp w = some t) : TrOk w t := by
  unfold memOp at h
  split at h <;> rename_i hop
  · exact memOp31_ok w hop t (by simp only [memOp, hop]; exact h)
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; exact psq_ok w (by omega))
    | (simp only [Option.some.injEq] at h; subst h; first | exact lmw_ok w hop | exact stmw_ok w hop)
    | (apply fpMemD_ok w _ _ t h; intro s; simp only [Ppc.execCore, hop]
       by_cases h0 : fld w 11 15 = 0 <;> simp [h0, rA, rD]; done)
    | (simp only [loadOp, storeOp, loadVal, storeVal, bind, Option.bind, pure, Option.some.injEq] at h; subst h
       apply memTr_ok <;> intro s <;> (try intro hr) <;> (try simp only [Ppc.execCore, hop]) <;>
       by_cases h0 : fld w 11 15 = 0 <;>
       simp_all [eaD, ldA0, ldg, stg, rA, rD, ramCheck, lsl0, advance, Ppc.State.next, Ppc.State.external, lhz_eq, lha_eq, sth_eq]
       done)
theorem translateCore_ok (w : W) (t : Tr) (h : translateCore w = some t) : TrOk w t := by
  unfold translateCore at h
  split at h
  · rename_i t' hm; simp only [Option.some.injEq] at h; subst h; exact memOp_ok w t' hm
  · cases hp : plainOp w with
    | none => simp [hp] at h
    | some body =>
      simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
      constructor
      · intro s; rfl
      · intro c s hc; simp at hc
      · intro s _; exact plainOp_ok w s body hp

/-- A translation meets `TrOk`, and it checks MSR[FP] exactly when the instruction uses
floating point. -/
theorem translate_ok (w : W) (t : Tr) (h : translate w = some t) : TrOk w t ∧ t.fp = Ppc.usesFp w := by
  unfold translate at h
  cases hc : translateCore w with
  | none => simp [hc] at h
  | some t0 =>
    simp only [hc, Option.map_some, Option.some.injEq] at h; subst h
    have h0 := translateCore_ok w t0 hc
    exact ⟨⟨h0.view, h0.stop, h0.go⟩, rfl⟩

end Proof
