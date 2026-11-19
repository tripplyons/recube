import Proof.Psq.Base

/-! `psq_st` setup and the store of one element, one lemma per defined quantization type. -/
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
  simp only [] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.setsFlags, h7, h9]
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
  simp only [] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.setsFlags, h7, h9]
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
  simp only [] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.setsFlags, h7, h9]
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
  simp only [] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.setsFlags, h7, h9]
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
  simp only [] at hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [psqSetup, lsl0, LogOp.setsFlags, h7, h9]
  all_goals (simp at hp ⊢; exact hp)

theorem qputV0 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 0#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write32 (toPpc t).mem x (Fp.storeS v) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, hd, FOp2.applyS, stfs_eq, lt_flags]

theorem qputF0 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 0#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (hd : t.d 0 = v) :
    (execAll qput t).r (.reg x1) = x ∧ (execAll qput t).r (.reg x9) = 0#32 ∧
    (execAll qput t).r (.reg x10) = 24#32 ∧ (execAll qput t).r (.reg x11) = Fp.pow2S sc ∧
    (execAll qput t).r (.reg x13) = t.r (.reg x13) ∧ (execAll qput t).r (.reg x14) = t.r (.reg x14) ∧
    (execAll qput t).r (.reg x15) = t.r (.reg x15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, hd]

theorem qputV4 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 4#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 255#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write8 (toPpc t).mem x ((Fp.quant v sc 0 255).extractLsb' 0 8) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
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
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV5 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 5#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 0#32)
    (h15 : t.r (.reg x15) = 65535#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write16 (toPpc t).mem x ((Fp.quant v sc 0 65535).extractLsb' 0 16) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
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
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV6 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 6#32)
    (h10 : t.r (.reg x10) = 24#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294967168#32)
    (h15 : t.r (.reg x15) = 127#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write8 (toPpc t).mem x ((Fp.quant v sc (-128) 127).extractLsb' 0 8) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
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
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, h14, h15, hd]

theorem qputV7 (t : State) (x : W) (v : Fp.D) (sc : Int) (h1 : t.r (.reg x1) = x) (h9 : t.r (.reg x9) = 7#32)
    (h10 : t.r (.reg x10) = 16#32) (h11 : t.r (.reg x11) = Fp.pow2S sc) (h14 : t.r (.reg x14) = 4294934528#32)
    (h15 : t.r (.reg x15) = 32767#32) (hd : t.d 0 = v) :
    toPpc (execAll qput t) = { toPpc t with mem := Mem.write16 (toPpc t).mem x ((Fp.quant v sc (-32768) 32767).extractLsb' 0 16) } := by
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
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
  simp [qput, stfsVal, lsl0, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags,
    h1, h9, h10, h11, h14, h15, hd]

end Proof
