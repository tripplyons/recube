import Proof.PsqBase

/-! Editable. `psq_st` body: one lemma per defined quantization type. -/

namespace Proof
open Spec Arm Impl Lemmas

theorem setupS0 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 0#32) :
    toPpc (execAll (psqSetup false) t) = toPpc t ∧ (execAll (psqSetup false) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup false) t).r (.reg x9) = 0#32 ∧ (execAll (psqSetup false) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup false) t).r (.reg x11) = Fp.pow2S (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) ∧
    (execAll (psqSetup false) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup false) t).r (.reg x13) = 4#32 := by
  have hb : (g >>> 8 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_pos _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupS4 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 4#32) :
    toPpc (execAll (psqSetup false) t) = toPpc t ∧ (execAll (psqSetup false) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup false) t).r (.reg x9) = 4#32 ∧ (execAll (psqSetup false) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup false) t).r (.reg x11) = Fp.pow2S (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) ∧
    (execAll (psqSetup false) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup false) t).r (.reg x13) = 1#32 ∧
    (execAll (psqSetup false) t).r (.reg x14) = 0#32 ∧ (execAll (psqSetup false) t).r (.reg x15) = 255#32 := by
  have hb : (g >>> 8 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_pos _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupS5 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 5#32) :
    toPpc (execAll (psqSetup false) t) = toPpc t ∧ (execAll (psqSetup false) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup false) t).r (.reg x9) = 5#32 ∧ (execAll (psqSetup false) t).r (.reg x10) = 16#32 ∧
    (execAll (psqSetup false) t).r (.reg x11) = Fp.pow2S (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) ∧
    (execAll (psqSetup false) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup false) t).r (.reg x13) = 2#32 ∧
    (execAll (psqSetup false) t).r (.reg x14) = 0#32 ∧ (execAll (psqSetup false) t).r (.reg x15) = 65535#32 := by
  have hb : (g >>> 8 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_pos _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupS6 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 6#32) :
    toPpc (execAll (psqSetup false) t) = toPpc t ∧ (execAll (psqSetup false) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup false) t).r (.reg x9) = 6#32 ∧ (execAll (psqSetup false) t).r (.reg x10) = 24#32 ∧
    (execAll (psqSetup false) t).r (.reg x11) = Fp.pow2S (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) ∧
    (execAll (psqSetup false) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup false) t).r (.reg x13) = 1#32 ∧
    (execAll (psqSetup false) t).r (.reg x14) = 4294967168#32 ∧ (execAll (psqSetup false) t).r (.reg x15) = 127#32 := by
  have hb : (g >>> 8 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_pos _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem setupS7 (t : State) (g : W) (h7 : t.r (.reg x7) = g) (h9 : t.r (.reg x9) = 7#32) :
    toPpc (execAll (psqSetup false) t) = toPpc t ∧ (execAll (psqSetup false) t).r (.reg x1) = t.r (.reg x1) ∧
    (execAll (psqSetup false) t).r (.reg x9) = 7#32 ∧ (execAll (psqSetup false) t).r (.reg x10) = 16#32 ∧
    (execAll (psqSetup false) t).r (.reg x11) = Fp.pow2S (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) ∧
    (execAll (psqSetup false) t).r (.reg x12) = 2#32 ∧ (execAll (psqSetup false) t).r (.reg x13) = 2#32 ∧
    (execAll (psqSetup false) t).r (.reg x14) = 4294934528#32 ∧ (execAll (psqSetup false) t).r (.reg x15) = 32767#32 := by
  have hb : (g >>> 8 &&& 63#32).toNat < 64 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hp := pow2_pos _ hb
  simp only [BitVec.shiftLeft_eq', BitVec.sshiftRight_eq'] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem qputV0 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 0#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write32 (toPpc t).mem x (Fp.storeS v) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, hd, FOp2.applyS, stfs_eq, lt_flags]

theorem qputF0 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 0#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 0#32 ∧
    (execAll qput t).r (.reg x10) = 24#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, hd]

theorem qputV4 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 4#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 255#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write8 (toPpc t).mem x ((Fp.quant v sc 0 255).extractLsb' 0 8) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd, FOp2.applyS, wr8_merge, Fp.quant, lt_flags]
  simp only [gt_flags _ _ _ (by decide : ~~~(4294967040#32) = 255#32)]
  rw [clamp _ _ _ (by decide)]
  rfl

theorem qputF4 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 4#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 255#32) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 4#32 ∧
    (execAll qput t).r (.reg x10) = 24#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV5 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 5#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 65535#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write16 (toPpc t).mem x ((Fp.quant v sc 0 65535).extractLsb' 0 16) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd, FOp2.applyS, wr16_merge, Fp.quant, lt_flags]
  simp only [gt_flags _ _ _ (by decide : ~~~(4294901760#32) = 65535#32)]
  rw [clamp _ _ _ (by decide)]
  rfl

theorem qputF5 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 5#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 65535#32) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 5#32 ∧
    (execAll qput t).r (.reg x10) = 16#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV6 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 6#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294967168#32)
    (h15 : t.r (.reg x15) = 127#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write8 (toPpc t).mem x ((Fp.quant v sc (-128) 127).extractLsb' 0 8) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd, FOp2.applyS, wr8_merge, Fp.quant, lt_flags]
  simp only [gt_flags _ _ _ (by decide : ~~~(4294967168#32) = 127#32)]
  rw [clamp _ _ _ (by decide)]
  rfl

theorem qputF6 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 6#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294967168#32)
    (h15 : t.r (.reg x15) = 127#32) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 6#32 ∧
    (execAll qput t).r (.reg x10) = 24#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV7 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 7#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294934528#32)
    (h15 : t.r (.reg x15) = 32767#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write16 (toPpc t).mem x ((Fp.quant v sc (-32768) 32767).extractLsb' 0 16) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd, FOp2.applyS, wr16_merge, Fp.quant, lt_flags]
  simp only [gt_flags _ _ _ (by decide : ~~~(4294934528#32) = 32767#32)]
  rw [clamp _ _ _ (by decide)]
  rfl

theorem qputF7 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 7#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294934528#32)
    (h15 : t.r (.reg x15) = 32767#32) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 7#32 ∧
    (execAll qput t).r (.reg x10) = 16#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, sw_sw,
    h1, h9, h10, h11, h14, h15, hd]

theorem storeBody0 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 0#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 0#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 0 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupS0 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF0 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) e0
  have b0 := qputV0 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 4#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF0 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 4#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) f0
    have c0 := qputV0 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 4#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody4 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 4#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 4#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 4 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS4 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF4 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV4 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 1#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF4 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV4 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody5 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 5#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 5#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 5 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS5 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF5 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV5 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 2#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF5 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV5 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody6 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 6#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 6#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 6 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS6 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF6 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV6 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 1#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF6 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV6 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody7 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 7#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 7#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 7 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS7 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF7 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV7 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 2#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true, if_false]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF7 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV7 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

end Proof
