import Spec

/-! Editable. Bit-vector facts that connect AArch64 operations to PowerPC semantics. -/
namespace Lemmas
open Spec Arm

theorem awc_fst (a b : W) (c : Bool) : (addWithCarry a b c).1 = a + b + (if c then 1 else 0) := by
  simp only [addWithCarry]
  apply BitVec.eq_of_toNat_eq
  cases c <;> simp [BitVec.toNat_add, Nat.add_mod]

theorem add_not_add_one (a b : W) : b + ~~~a + 1 = b - a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not] at *
  omega

/-! Flags of `subs _, a, b`. -/

theorem sub_z (a b : W) : (addWithCarry a (~~~b) true).2.2.1 = decide (a = b) := by
  simp only [addWithCarry, Bool.toNat_true]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.reducePow] at ha hb
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro e
    have e2 := congrArg BitVec.toNat e
    simp [BitVec.toNat_not] at e2
    apply BitVec.eq_of_toNat_eq
    omega
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_not]
    omega

theorem sub_c (a b : W) : (addWithCarry a (~~~b) true).2.2.2.1 = !(a.ult b) := by
  simp only [addWithCarry, BitVec.ult, BitVec.toNat_not, Bool.toNat_true]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.reducePow] at *
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem sub_n_ne_v (a b : W) :
    ((addWithCarry a (~~~b) true).2.1 != (addWithCarry a (~~~b) true).2.2.2.2) = a.slt b := by
  simp only [addWithCarry, BitVec.slt, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, BitVec.toNat_not, Bool.toNat_true]
  have ha := a.isLt; have hb := b.isLt
  simp only [Nat.reducePow, Nat.add_one_sub_one] at *
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  by_cases h1 : 2 * A < 4294967296 <;> by_cases h2 : 2 * B < 4294967296 <;>
    by_cases h4 : 2 * (4294967295 - B) < 4294967296 <;>
    by_cases h5 : 2 * ((A + (4294967295 - B) + 1) % 4294967296) < 4294967296 <;>
    simp only [h1, h2, h4, h5, if_true, if_false] <;>
    (rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]) <;> omega


/-! Single bits. -/

theorem shr_and_one (v : W) (k : Nat) (_hk : k < 32) :
    (v >>> k) &&& 1 = if v.getLsbD k then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · subst h0; cases hv : v.getLsbD k <;> simp [hv]
  · cases hv : v.getLsbD k <;> simp [h0]

theorem shr31 (v : W) : v >>> 31 = if v.getLsbD 31 then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · subst h0; cases hv : v.getLsbD 31 <;> simp_all
  · have : 31 + i ≥ 32 := by omega
    cases hv : v.getLsbD 31 <;> simp [h0, BitVec.getLsbD_of_ge v (31 + i) this]

theorem and_bit_eq_zero (v : W) (k : Nat) (hk : k < 32) :
    decide ((v &&& ((1 : W) <<< k)) = 0) = !v.getLsbD k := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h
    have := congrArg (fun x => x.getLsbD k) h
    simpa [hk] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hik : i = k
    · subst hik; simp [h]
    · simp; intro _ h2; omega

/-- XER[CA] update as a bit insert. -/
theorem setCa_eq (x : W) (c : Bool) :
    (if c then x ||| (0x20000000 : W) else x &&& ~~~(0x20000000 : W)) =
      (x &&& ~~~(0x20000000 : W)) ||| ((if c then 1 else 0 : W) <<< 29) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;> simp

/-! Byte order. -/

theorem bswap32_append (x0 x1 x2 x3 : BitVec 8) : bswap32 (x0 ++ x1 ++ x2 ++ x3) = x3 ++ x2 ++ x1 ++ x0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem bswap32_byte0 (v : W) : (bswap32 v).extractLsb' 0 8 = v.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem bswap32_byte1 (v : W) : (bswap32 v).extractLsb' 8 8 = v.extractLsb' 16 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem bswap32_byte2 (v : W) : (bswap32 v).extractLsb' 16 8 = v.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem bswap32_byte3 (v : W) : (bswap32 v).extractLsb' 24 8 = v.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem load32 (m : Mem) (a : W) : bswap32 (loadLE .w m a) = Mem.read32 m a := by
  simp [loadLE, Mem.read32, bswap32_append]

theorem store32 (m : Mem) (a v : W) : storeLE .w m a (bswap32 v) = Mem.write32 m a v := by
  simp [storeLE, Mem.write32, bswap32_byte0, bswap32_byte1, bswap32_byte2, bswap32_byte3]

/-! Rotates and products. -/

theorem rotr_eq_rotl (v : W) (sh : Nat) (h : sh < 32) : v.rotateRight ((32 - sh) % 32) = v.rotateLeft sh := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  have h2 : sh % 32 = sh := Nat.mod_eq_of_lt h
  by_cases h0 : sh = 0
  · subst h0; simp [hi]
  · have h4 : (32 - sh) % 32 = 32 - sh := Nat.mod_eq_of_lt (by omega)
    have h5 : 32 - (32 - sh) = sh := by omega
    simp [h2, h4, h5]

theorem high32 (x : BitVec 64) : (x >>> 32).setWidth 32 = x.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem mulhwu_eq (a b : W) :
    ((BitVec.ofNat 64 (a.toNat * b.toNat)) >>> 32).setWidth 32 = BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hab : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by decide
  simp [Nat.mod_eq_of_lt hab, Nat.shiftRight_eq_div_pow]

/-! Halfwords, byte reversal, sign extension, carry in. -/

set_option linter.unusedSimpArgs false

-- Prove a 32-bit equality bit by bit.
set_option hygiene false in
macro "bits32" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl))

theorem extsh_eq (x : W) : (x <<< 16).sshiftRight 16 = (x.extractLsb' 0 16).signExtend 32 := by
  bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem extsb_eq (x : W) : (x <<< 24).sshiftRight 24 = (x.extractLsb' 0 8).signExtend 32 := by
  bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem loadH_eq (m : Mem) (a : W) : loadLE .h m a = 0#8 ++ 0#8 ++ m (a + 1) ++ m a := by
  simp only [loadLE]; bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem lhz_eq (m : Mem) (a : W) : bswap32 (loadLE .h m a) >>> 16 = (Mem.read16 m a).setWidth 32 := by
  rw [loadH_eq, bswap32_append]; simp only [Mem.read16]
  bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem lha_eq (m : Mem) (a : W) : (bswap32 (loadLE .h m a)).sshiftRight 16 = (Mem.read16 m a).signExtend 32 := by
  rw [loadH_eq, bswap32_append]; simp only [Mem.read16]
  bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem lhbrx_eq (m : Mem) (a : W) : loadLE .h m a = (m (a + 1) ++ m a).setWidth 32 := rfl
theorem lhz_eq' (m : Mem) (a : W) : bswap32 ((m (a + 1#32) ++ m a).setWidth 32) >>> 16 = (Mem.read16 m a).setWidth 32 :=
  lhz_eq m a
theorem lha_eq' (m : Mem) (a : W) :
    (bswap32 ((m (a + 1#32) ++ m a).setWidth 32)).sshiftRight 16 = (Mem.read16 m a).signExtend 32 := lha_eq m a

theorem lwbrx_eq (m : Mem) (a : W) : loadLE .w m a = bswap32 (Mem.read32 m a) := by
  simp [loadLE, Mem.read32, bswap32_append]

-- Prove an 8-bit equality bit by bit.
set_option hygiene false in
macro "bits8" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl))

theorem sth_b0 (v : W) : (bswap32 v >>> 16).extractLsb' 0 8 = (v.extractLsb' 0 16).extractLsb' 8 8 := by
  bits8 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp
theorem sth_b1 (v : W) : (bswap32 v >>> 16).extractLsb' 8 8 = (v.extractLsb' 0 16).extractLsb' 0 8 := by
  bits8 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp
theorem sth_eq (m : Mem) (a v : W) :
    storeLE .h m a (bswap32 v >>> 16) = Mem.write16 m a (v.extractLsb' 0 16) := by
  simp only [storeLE, Mem.write16, sth_b0, sth_b1]

theorem sthbrx_b0 (v : W) : (v.extractLsb' 0 8 ++ v.extractLsb' 8 8).extractLsb' 8 8 = v.extractLsb' 0 8 := by
  bits8 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp
theorem sthbrx_b1 (v : W) : (v.extractLsb' 0 8 ++ v.extractLsb' 8 8).extractLsb' 0 8 = v.extractLsb' 8 8 := by
  bits8 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp
theorem sthbrx_eq (m : Mem) (a v : W) :
    storeLE .h m a v = Mem.write16 m a (v.extractLsb' 0 8 ++ v.extractLsb' 8 8) := by
  simp only [storeLE, Mem.write16, sthbrx_b0, sthbrx_b1]

theorem sth_bytes (v : W) :
    (bswap32 v >>> 16).extractLsb' 0 8 ++ (bswap32 v >>> 16).extractLsb' 8 8 = v.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem bswap32_bswap32 (v : W) : bswap32 (bswap32 v) = v := by
  bits32 <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb', bswap32] <;> simp

theorem stwbrx_eq (m : Mem) (a v : W) : storeLE .w m a v = Mem.write32 m a (bswap32 v) := by
  rw [← store32, bswap32_bswap32]

theorem awc_self_c (y : W) : (addWithCarry y y false).2.2.2.1 = y.msb := by
  simp only [addWithCarry, Bool.toNat_false, Nat.add_zero, BitVec.msb_eq_decide]
  have := y.isLt
  by_cases h : 2 ^ 31 ≤ y.toNat <;> simp [h] <;> omega

theorem caIn_c (x : W) : (addWithCarry (x <<< 2) (x <<< 2) false).2.2.2.1 = x.getLsbD 29 := by
  rw [awc_self_c, BitVec.msb_eq_getLsbD_last]
  simp [BitVec.getLsbD_shiftLeft]
end Lemmas
