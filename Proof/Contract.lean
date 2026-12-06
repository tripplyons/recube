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

theorem ramCheck_ne (s : State) :
    Cond.ne.holds (execAll ramCheck s) = !isRam (s.r (.reg x1)) := by
  generalize ha : s.r (.reg x1) = a
  have hz := sub_z (a >>> 26) 32#32
  have h1 : (a >>> 26 = 32#32) ↔ ((a ^^^ 0x80000000#32).ult 0x04000000#32 = true) := by
    have hult : ((a ^^^ 0x80000000#32).ult 0x04000000#32 = true) ↔ ((a ^^^ 0x80000000#32) >>> 26 = 0#32) := by
      simp only [BitVec.ult, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat, decide_eq_true_eq]
      omega
    have hdist : (a ^^^ 0x80000000#32) >>> 26 = (a >>> 26) ^^^ 32#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [BitVec.getLsbD_ushiftRight]
    rw [hult, hdist]
    constructor
    · intro h; rw [h]; decide
    · intro h; have := congrArg (· ^^^ 32#32) h; simpa [BitVec.xor_assoc] using this
  simp only [ramCheck, execAll_cons, execAll_nil, exec_log, exec_subsImm, Option.getD_some,
    LogOp.setsFlags, Bool.false_eq_true, if_false, LogOp.apply, Shift.apply, r_zr,
    r_w_same, Cond.holds, flags_z, ha, isRam]
  have h32 : (BitVec.setWidth 32 (32 : BitVec 12) <<< 0) = 32#32 := by decide
  have h26 : ((26 : Fin 32) : Nat) = 26 := rfl
  have h0 : ((0 : W) ||| a >>> 26) = a >>> 26 := BitVec.zero_or
  rw [h26, h0, h32, hz]
  cases h : (a ^^^ 0x80000000#32).ult 0x04000000#32
  · have hne : a >>> 26 ≠ 32#32 := fun e => by rw [h1.mp e] at h; cases h
    simp [hne]; simp [BitVec.ult] at h; exact h
  · have heq : a >>> 26 = 32#32 := h1.mpr h
    simp [heq]; simp [BitVec.ult] at h; exact h

theorem ramCheck_view (s : State) : toPpc (execAll ramCheck s) = toPpc s := by
  simp [ramCheck]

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
    simp only [memTr, execAll_append, ramCheck_ne, Bool.not_eq_true'] at hh
    exact hs s hh
  · intro s h
    have hh := h _ rfl
    simp only [memTr, execAll_append, ramCheck_ne, Bool.not_eq_false'] at hh
    simp only [memTr, execAll_append]; exact hg s hh

end Proof
