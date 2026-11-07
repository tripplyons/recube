import Proof.PsqBase

/-! Editable. `psq_l` body: one lemma per defined quantization type. -/

namespace Proof
open Spec Arm Impl Lemmas

theorem qget0 (t : State) (x : W) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 0#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S (-sc)) (h12 : t.r (.reg x12) = 2#32) :
    (execAll qget t).d 0 = Fp.loadS (Mem.read32 (toPpc t).mem x) ∧ toPpc (execAll qget t) = toPpc t ∧
    (execAll qget t).r (.reg x1) = x ∧ (execAll qget t).r (.reg x9) = 0#32 ∧
    (execAll qget t).r (.reg x10) = 24#32 ∧ (execAll qget t).r (.reg x11) = Fp.pow2S (-sc) ∧
    (execAll qget t).r (.reg x12) = 2#32 ∧ (execAll qget t).r (.reg x13) = t.r (.reg x13) ∧
    (execAll qget t).d 3 = t.d 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qget, lfsVal, lsl0, load32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, sw_sw,
    h1, h9, h10, h11, h12, rd_lsr24, rd_lsr16, rd_asr24, rd_asr16, Fp.dequant, FOp2.applyS]

theorem qget4 (t : State) (x : W) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 4#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S (-sc)) (h12 : t.r (.reg x12) = 2#32) :
    (execAll qget t).d 0 = Fp.dequant ((Mem.read8 (toPpc t).mem x).setWidth 32) sc ∧ toPpc (execAll qget t) = toPpc t ∧
    (execAll qget t).r (.reg x1) = x ∧ (execAll qget t).r (.reg x9) = 4#32 ∧
    (execAll qget t).r (.reg x10) = 24#32 ∧ (execAll qget t).r (.reg x11) = Fp.pow2S (-sc) ∧
    (execAll qget t).r (.reg x12) = 2#32 ∧ (execAll qget t).r (.reg x13) = t.r (.reg x13) ∧
    (execAll qget t).d 3 = t.d 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qget, lfsVal, lsl0, load32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, sw_sw,
    h1, h9, h10, h11, h12, rd_lsr24, rd_lsr16, rd_asr24, rd_asr16, Fp.dequant, FOp2.applyS]

theorem qget5 (t : State) (x : W) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 5#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S (-sc)) (h12 : t.r (.reg x12) = 2#32) :
    (execAll qget t).d 0 = Fp.dequant ((Mem.read16 (toPpc t).mem x).setWidth 32) sc ∧ toPpc (execAll qget t) = toPpc t ∧
    (execAll qget t).r (.reg x1) = x ∧ (execAll qget t).r (.reg x9) = 5#32 ∧
    (execAll qget t).r (.reg x10) = 16#32 ∧ (execAll qget t).r (.reg x11) = Fp.pow2S (-sc) ∧
    (execAll qget t).r (.reg x12) = 2#32 ∧ (execAll qget t).r (.reg x13) = t.r (.reg x13) ∧
    (execAll qget t).d 3 = t.d 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qget, lfsVal, lsl0, load32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, sw_sw,
    h1, h9, h10, h11, h12, rd_lsr24, rd_lsr16, rd_asr24, rd_asr16, Fp.dequant, FOp2.applyS]

theorem qget6 (t : State) (x : W) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 6#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S (-sc)) (h12 : t.r (.reg x12) = 2#32) :
    (execAll qget t).d 0 = Fp.dequant ((Mem.read8 (toPpc t).mem x).signExtend 32) sc ∧ toPpc (execAll qget t) = toPpc t ∧
    (execAll qget t).r (.reg x1) = x ∧ (execAll qget t).r (.reg x9) = 6#32 ∧
    (execAll qget t).r (.reg x10) = 24#32 ∧ (execAll qget t).r (.reg x11) = Fp.pow2S (-sc) ∧
    (execAll qget t).r (.reg x12) = 2#32 ∧ (execAll qget t).r (.reg x13) = t.r (.reg x13) ∧
    (execAll qget t).d 3 = t.d 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qget, lfsVal, lsl0, load32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, sw_sw,
    h1, h9, h10, h11, h12, rd_lsr24, rd_lsr16, rd_asr24, rd_asr16, Fp.dequant, FOp2.applyS]

theorem qget7 (t : State) (x : W) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 7#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S (-sc)) (h12 : t.r (.reg x12) = 2#32) :
    (execAll qget t).d 0 = Fp.dequant ((Mem.read16 (toPpc t).mem x).signExtend 32) sc ∧ toPpc (execAll qget t) = toPpc t ∧
    (execAll qget t).r (.reg x1) = x ∧ (execAll qget t).r (.reg x9) = 7#32 ∧
    (execAll qget t).r (.reg x10) = 16#32 ∧ (execAll qget t).r (.reg x11) = Fp.pow2S (-sc) ∧
    (execAll qget t).r (.reg x12) = 2#32 ∧ (execAll qget t).r (.reg x13) = t.r (.reg x13) ∧
    (execAll qget t).d 3 = t.d 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qget, lfsVal, lsl0, load32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, sw_sw,
    h1, h9, h10, h11, h12, rd_lsr24, rd_lsr16, rd_asr24, rd_asr16, Fp.dequant, FOp2.applyS]

theorem setupL0 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 0#32) :
    toPpc (execAll (psqSetup true) t) = toPpc t ∧ (execAll (psqSetup true) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup true) t).r (.reg x9) = 0#32 ∧ (execAll (psqSetup true) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup true) t).r (.reg x11) = Fp.pow2S (-(Fp.scaleOf (g >>> 24 &&& 63#32).toNat)) ∧
    (execAll (psqSetup true) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup true) t).r (.reg x13) = 4#32 := by
  have hb : (g >>> 24 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_neg _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupL4 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 4#32) :
    toPpc (execAll (psqSetup true) t) = toPpc t ∧ (execAll (psqSetup true) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup true) t).r (.reg x9) = 4#32 ∧ (execAll (psqSetup true) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup true) t).r (.reg x11) = Fp.pow2S (-(Fp.scaleOf (g >>> 24 &&& 63#32).toNat)) ∧
    (execAll (psqSetup true) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup true) t).r (.reg x13) = 1#32 := by
  have hb : (g >>> 24 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_neg _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupL5 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 5#32) :
    toPpc (execAll (psqSetup true) t) = toPpc t ∧ (execAll (psqSetup true) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup true) t).r (.reg x9) = 5#32 ∧ (execAll (psqSetup true) t).r (.reg x10) = 16#32 ∧
    (execAll (psqSetup true) t).r (.reg x11) = Fp.pow2S (-(Fp.scaleOf (g >>> 24 &&& 63#32).toNat)) ∧
    (execAll (psqSetup true) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup true) t).r (.reg x13) = 2#32 := by
  have hb : (g >>> 24 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_neg _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupL6 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 6#32) :
    toPpc (execAll (psqSetup true) t) = toPpc t ∧ (execAll (psqSetup true) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup true) t).r (.reg x9) = 6#32 ∧ (execAll (psqSetup true) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup true) t).r (.reg x11) = Fp.pow2S (-(Fp.scaleOf (g >>> 24 &&& 63#32).toNat)) ∧
    (execAll (psqSetup true) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup true) t).r (.reg x13) = 1#32 := by
  have hb : (g >>> 24 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_neg _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupL7 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 7#32) :
    toPpc (execAll (psqSetup true) t) = toPpc t ∧ (execAll (psqSetup true) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup true) t).r (.reg x9) = 7#32 ∧ (execAll (psqSetup true) t).r (.reg x10) = 16#32 ∧
    (execAll (psqSetup true) t).r (.reg x11) = Fp.pow2S (-(Fp.scaleOf (g >>> 24 &&& 63#32).toNat)) ∧
    (execAll (psqSetup true) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup true) t).r (.reg x13) = 2#32 := by
  have hb : (g >>> 24 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_neg _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem loadBody0 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 0#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g >>> 16 &&& 7#32) = 0#32) :
    toPpc (execAll (psqLoadBody w) t) =
      Ppc.psqLoad (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g >>> 16 &&& (7 : W)) = 0 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupL0 t g h7 h9
  unfold psqLoadBody
  simp only [execAll_append]
  generalize execAll (psqSetup true) t = s1 at a0 a1 a9 a10 a11 a12 a13
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := qget0 s1 ea _ (by rw [a1, h1]) a9 a10 a11 a12
  generalize execAll qget s1 = s2 at b0 b1 b2 b3 b4 b5 b6 b7
  unfold Ppc.psqLoad
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, b2, Fp.one]
  · simp only [hwb, if_false, execAll_append]
    have c := qget0 (execAll [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] (execAll [.fop1 .mov 3 0] s2))
      (ea + 4#32) (Fp.scaleOf (g >>> 24 &&& 63#32).toNat) (by simp [b2, b7, a13]) (by simp [b3]) (by simp [b4])
      (by simp [b5]) (by simp [b6])
    obtain ⟨c0, c1, c2, -, -, -, -, c7, c8⟩ := c
    generalize execAll qget _ = s5 at c0 c1 c2 c7 c8
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, c0, c1, c2, c7, c8, b7, a13, Fp.one, awc_cancel]

theorem loadBody4 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 4#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g >>> 16 &&& 7#32) = 4#32) :
    toPpc (execAll (psqLoadBody w) t) =
      Ppc.psqLoad (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g >>> 16 &&& (7 : W)) = 4 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupL4 t g h7 h9
  unfold psqLoadBody
  simp only [execAll_append]
  generalize execAll (psqSetup true) t = s1 at a0 a1 a9 a10 a11 a12 a13
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := qget4 s1 ea _ (by rw [a1, h1]) a9 a10 a11 a12
  generalize execAll qget s1 = s2 at b0 b1 b2 b3 b4 b5 b6 b7
  unfold Ppc.psqLoad
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, b2, Fp.one]
  · simp only [hwb, if_false, execAll_append]
    have c := qget4 (execAll [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] (execAll [.fop1 .mov 3 0] s2))
      (ea + 1#32) (Fp.scaleOf (g >>> 24 &&& 63#32).toNat) (by simp [b2, b7, a13]) (by simp [b3]) (by simp [b4])
      (by simp [b5]) (by simp [b6])
    obtain ⟨c0, c1, c2, -, -, -, -, c7, c8⟩ := c
    generalize execAll qget _ = s5 at c0 c1 c2 c7 c8
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, c0, c1, c2, c7, c8, b7, a13, Fp.one, awc_cancel]

theorem loadBody5 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 5#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g >>> 16 &&& 7#32) = 5#32) :
    toPpc (execAll (psqLoadBody w) t) =
      Ppc.psqLoad (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g >>> 16 &&& (7 : W)) = 5 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupL5 t g h7 h9
  unfold psqLoadBody
  simp only [execAll_append]
  generalize execAll (psqSetup true) t = s1 at a0 a1 a9 a10 a11 a12 a13
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := qget5 s1 ea _ (by rw [a1, h1]) a9 a10 a11 a12
  generalize execAll qget s1 = s2 at b0 b1 b2 b3 b4 b5 b6 b7
  unfold Ppc.psqLoad
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, b2, Fp.one]
  · simp only [hwb, if_false, execAll_append]
    have c := qget5 (execAll [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] (execAll [.fop1 .mov 3 0] s2))
      (ea + 2#32) (Fp.scaleOf (g >>> 24 &&& 63#32).toNat) (by simp [b2, b7, a13]) (by simp [b3]) (by simp [b4])
      (by simp [b5]) (by simp [b6])
    obtain ⟨c0, c1, c2, -, -, -, -, c7, c8⟩ := c
    generalize execAll qget _ = s5 at c0 c1 c2 c7 c8
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, c0, c1, c2, c7, c8, b7, a13, Fp.one, awc_cancel]

theorem loadBody6 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 6#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g >>> 16 &&& 7#32) = 6#32) :
    toPpc (execAll (psqLoadBody w) t) =
      Ppc.psqLoad (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g >>> 16 &&& (7 : W)) = 6 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupL6 t g h7 h9
  unfold psqLoadBody
  simp only [execAll_append]
  generalize execAll (psqSetup true) t = s1 at a0 a1 a9 a10 a11 a12 a13
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := qget6 s1 ea _ (by rw [a1, h1]) a9 a10 a11 a12
  generalize execAll qget s1 = s2 at b0 b1 b2 b3 b4 b5 b6 b7
  unfold Ppc.psqLoad
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, b2, Fp.one]
  · simp only [hwb, if_false, execAll_append]
    have c := qget6 (execAll [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] (execAll [.fop1 .mov 3 0] s2))
      (ea + 1#32) (Fp.scaleOf (g >>> 24 &&& 63#32).toNat) (by simp [b2, b7, a13]) (by simp [b3]) (by simp [b4])
      (by simp [b5]) (by simp [b6])
    obtain ⟨c0, c1, c2, -, -, -, -, c7, c8⟩ := c
    generalize execAll qget _ = s5 at c0 c1 c2 c7 c8
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, c0, c1, c2, c7, c8, b7, a13, Fp.one, awc_cancel]

theorem loadBody7 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 7#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g >>> 16 &&& 7#32) = 7#32) :
    toPpc (execAll (psqLoadBody w) t) =
      Ppc.psqLoad (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g >>> 16 &&& (7 : W)) = 7 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupL7 t g h7 h9
  unfold psqLoadBody
  simp only [execAll_append]
  generalize execAll (psqSetup true) t = s1 at a0 a1 a9 a10 a11 a12 a13
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := qget7 s1 ea _ (by rw [a1, h1]) a9 a10 a11 a12
  generalize execAll qget s1 = s2 at b0 b1 b2 b3 b4 b5 b6 b7
  unfold Ppc.psqLoad
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, b2, Fp.one]
  · simp only [hwb, if_false, execAll_append]
    have c := qget7 (execAll [.addReg false (.reg x1) (.reg x1) (.reg x13) .lsl 0] (execAll [.fop1 .mov 3 0] s2))
      (ea + 2#32) (Fp.scaleOf (g >>> 24 &&& 63#32).toNat) (by simp [b2, b7, a13]) (by simp [b3]) (by simp [b4])
      (by simp [b5]) (by simp [b6])
    obtain ⟨c0, c1, c2, -, -, -, -, c7, c8⟩ := c
    generalize execAll qget _ = s5 at c0 c1 c2 c7 c8
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, oneD, stF, stF1, stg, advance, Ppc.State.next, Ppc.State.setPs, Ppc.qsize, Ppc.State.setPs0,
      rD, rA, LogOp.apply64, Shift.apply64, FOp1.apply, psqTail, hu, b0, b1, a0, c0, c1, c2, c7, c8, b7, a13, Fp.one, awc_cancel]

end Proof
