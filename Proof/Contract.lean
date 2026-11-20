import Proof.Plain

/-! The contract that the code for one guest instruction meets, and its proof for a
memory access guarded by the RAM check. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

/-- The code for one guest instruction is correct: `pre` keeps the guest view; a taken
guard means the guest needs its environment; otherwise the body simulates the guest. -/
structure TrOk (w : W) (t : Tr) : Prop where
  view : ∀ s, toPpc (execAll t.pre s) = toPpc s
  stop : ∀ c s, t.guard = some c → c.holds (execAll t.pre s) = true →
    Ppc.execCore w (toPpc s) = (toPpc s).external
  go : ∀ s, (∀ c, t.guard = some c → c.holds (execAll t.pre s) = false) →
    toPpc (execAll t.body (execAll t.pre s)) = Ppc.execCore w (toPpc s)

theorem ramCheck_hs (s : State) :
    Cond.hs.holds (execAll ramCheck s) = !isRam (s.r (.reg x1)) := by
  generalize ha : s.r (.reg x1) = a
  have hc := sub_c (a ^^^ 2147483648#32) 0x04000000#32
  simp at hc
  simp [ramCheck, isRam, ha, lsl0, hc, BitVec.ult]

theorem ramCheck_view (s : State) : toPpc (execAll ramCheck s) = toPpc s := by
  simp [ramCheck, lsl0]

theorem memTr_ok (w : W) (ea body : List Instr)
    (hv : ∀ s, toPpc (execAll ea s) = toPpc s)
    (hs : ∀ s, isRam ((execAll ea s).r (.reg x1)) = false → Ppc.execCore w (toPpc s) = (toPpc s).external)
    (hg : ∀ s, isRam ((execAll ea s).r (.reg x1)) = true →
      toPpc (execAll body (execAll ramCheck (execAll ea s))) = Ppc.execCore w (toPpc s)) :
    TrOk w (memTr ea body) := by
  constructor
  · intro s; simp only [memTr, execAll_append, ramCheck_view, hv]
  · intro c s hc hh
    simp only [memTr, Option.some.injEq] at hc; subst hc
    simp only [memTr, execAll_append, ramCheck_hs, Bool.not_eq_true'] at hh
    exact hs s hh
  · intro s h
    have hh := h _ rfl
    simp only [memTr, execAll_append, ramCheck_hs, Bool.not_eq_false'] at hh
    simp only [memTr, execAll_append]; exact hg s hh

end Proof
