import Proof.Mem

/-! Editable. Lemmas for the paired-single loads and stores (`psq_l`, `psq_st`). -/

namespace Proof
open Spec Arm Impl Lemmas


theorem awc_cancel (a b c : W) (h : ~~~b = c) : (addWithCarry (a + b) c true).1 = a := by
  subst h; rw [awc_sub]; exact BitVec.add_sub_cancel a b

theorem ne_add (x : W) (k : Nat) (h1 : 0 < k) (h2 : k < 4) : x + BitVec.ofNat 32 k ≠ x := by
  intro h
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at this
  omega

theorem m8_3 (q : W) (a b c d : BitVec 8) :
    ((q <<< 24) ||| ((a ++ b ++ c ++ d) &&& 16777215#32)).extractLsb' 24 8 = q.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m8_2 (q : W) (a b c d : BitVec 8) :
    ((q <<< 24) ||| ((a ++ b ++ c ++ d) &&& 16777215#32)).extractLsb' 16 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m8_1 (q : W) (a b c d : BitVec 8) :
    ((q <<< 24) ||| ((a ++ b ++ c ++ d) &&& 16777215#32)).extractLsb' 8 8 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m8_0 (q : W) (a b c d : BitVec 8) :
    ((q <<< 24) ||| ((a ++ b ++ c ++ d) &&& 16777215#32)).extractLsb' 0 8 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m16_3 (q : W) (a b c d : BitVec 8) :
    ((q <<< 16) ||| ((a ++ b ++ c ++ d) &&& 65535#32)).extractLsb' 24 8 = q.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m16_2 (q : W) (a b c d : BitVec 8) :
    ((q <<< 16) ||| ((a ++ b ++ c ++ d) &&& 65535#32)).extractLsb' 16 8 = q.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m16_1 (q : W) (a b c d : BitVec 8) :
    ((q <<< 16) ||| ((a ++ b ++ c ++ d) &&& 65535#32)).extractLsb' 8 8 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem m16_0 (q : W) (a b c d : BitVec 8) :
    ((q <<< 16) ||| ((a ++ b ++ c ++ d) &&& 65535#32)).extractLsb' 0 8 = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append] <;> simp

theorem wr8_merge (m : Mem) (x q : W) :
    Mem.write32 m x ((q <<< 24) ||| (Mem.read32 m x &&& 16777215#32)) = Mem.write8 m x (q.extractLsb' 0 8) := by
  funext y
  simp only [Mem.write32, Mem.write8, Mem.read32, m8_3, m8_2, m8_1, m8_0]
  have h1 := ne_add x 1 (by decide) (by decide)
  have h2 := ne_add x 2 (by decide) (by decide)
  have h3 := ne_add x 3 (by decide) (by decide)
  by_cases e3 : y = x + 3#32 <;> by_cases e2 : y = x + 2#32 <;> by_cases e1 : y = x + 1#32 <;> by_cases e0 : y = x <;>
    simp_all

theorem wr16_merge (m : Mem) (x q : W) :
    Mem.write32 m x ((q <<< 16) ||| (Mem.read32 m x &&& 65535#32)) = Mem.write16 m x (q.extractLsb' 0 16) := by
  funext y
  simp only [Mem.write32, Mem.write16, Mem.write8, Mem.read32, m16_3, m16_2, m16_1, m16_0]
  have h1 := ne_add x 1 (by decide) (by decide)
  have h2 := ne_add x 2 (by decide) (by decide)
  have h3 := ne_add x 3 (by decide) (by decide)
  have e := ne_add (x + 1#32) 1 (by decide) (by decide)
  have f := ne_add (x + 1#32) 2 (by decide) (by decide)
  by_cases e3 : y = x + 3#32 <;> by_cases e2 : y = x + 2#32 <;> by_cases e1 : y = x + 1#32 <;> by_cases e0 : y = x <;>
    simp_all [BitVec.add_assoc]

theorem lt_flags (a c : W) :
    ((addWithCarry a c true).2.1 = (addWithCarry a c true).2.2.2.2) = (a.slt (~~~c) = false) := by
  have h1 := sub_n_ne_v a (~~~c)
  simp only [BitVec.not_not] at h1
  rw [← h1]; apply propext
  cases (addWithCarry a c true).2.1 <;> cases (addWithCarry a c true).2.2.2.2 <;> simp

theorem gt_flags (a c b : W) (h : ~~~c = b) :
    ((addWithCarry a c true).2.2.1 = false ∧ a.slt b = false) = (b.slt a = true) := by
  subst h
  have h2 := sub_z a (~~~c)
  simp only [BitVec.not_not] at h2
  rw [h2]
  apply propext
  simp only [decide_eq_false_iff_not, BitVec.slt_iff_toInt_lt, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hb⟩
    have : a.toInt ≠ (~~~c).toInt := fun e => ha (BitVec.eq_of_toInt_eq e)
    omega
  · intro h; refine ⟨?_, by omega⟩
    intro e; subst e; omega

theorem clamp (i lo hi : W) (h : lo.toInt ≤ hi.toInt) :
    (if (if hi.slt i = true then hi else i).slt lo = true then lo else if hi.slt i = true then hi else i) =
      BitVec.ofInt 32 (max lo.toInt (min hi.toInt i.toInt)) := by
  by_cases h1 : hi.toInt < i.toInt
  · have : max lo.toInt (min hi.toInt i.toInt) = hi.toInt := by omega
    rw [this, BitVec.ofInt_toInt]
    simp [BitVec.slt_iff_toInt_lt, h1]; omega
  · by_cases h2 : i.toInt < lo.toInt
    · have : max lo.toInt (min hi.toInt i.toInt) = lo.toInt := by omega
      rw [this, BitVec.ofInt_toInt]
      simp [BitVec.slt_iff_toInt_lt, h1, h2]
    · have : max lo.toInt (min hi.toInt i.toInt) = i.toInt := by omega
      rw [this, BitVec.ofInt_toInt]
      simp [BitVec.slt_iff_toInt_lt, h1, h2]

theorem ctx_gqr (s : State) (i : Nat) (hi : i < 8) :
    s.ctx (sprK (912 + i)) = Ppc.gqr (toPpc s) i := by
  simp only [sprK, toPpc, Ppc.gqr]
  congr 1; simp [Fin.ext_iff]; omega

/-- The spec's effective address of a `psq_l`/`psq_st` D-form. -/

def psqEa (w : W) (t : Ppc.State) : W :=
  (if fld w 0 5 % 2 = 1 then t.gpr (rA w) else if fld w 11 15 = 0 then 0 else t.gpr (rA w)) +
    (w.extractLsb' 0 12).signExtend 32

def psqTy (g : W) (load : Bool) : W := if load then g >>> 16 &&& 7#32 else g &&& 7#32

theorem psqTy_lt (g : W) (load : Bool) : (psqTy g load).toNat < 8 := by
  have h : ∀ v : W, (v &&& 7#32).toNat < 8 := fun v => by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  cases load <;> simp only [psqTy] <;> exact h _

theorem psqAddr_view (w : W) (load : Bool) (s : State) : toPpc (execAll (psqAddr w load) s) = toPpc s := by
  cases load <;> by_cases hu : fld w 0 5 % 2 = 1 <;> by_cases h0 : fld w 11 15 = 0 <;>
    simp [psqAddr, eaQ, ldA0, ldg, lsl0, hu, h0]

theorem psqAddr_regs (w : W) (load : Bool) (s : State) :
    (execAll (psqAddr w load) s).r (.reg x1) = psqEa w (toPpc s) ∧
    (execAll (psqAddr w load) s).r (.reg x7) = Ppc.gqr (toPpc s) (fld w 17 19) ∧
    (execAll (psqAddr w load) s).r (.reg x9) = psqTy (Ppc.gqr (toPpc s) (fld w 17 19)) load ∧
    (execAll (psqAddr w load) s).r (.reg x8) =
      if Ppc.qsize (psqTy (Ppc.gqr (toPpc s) (fld w 17 19)) load).toNat = 0 then 0x80000000 else 0 := by
  have hg := ctx_gqr s (fld w 17 19) (by have := fld_lt w 17 19; simp at this; omega)
  have ht := psqTy_lt (Ppc.gqr (toPpc s) (fld w 17 19)) load
  generalize ht' : psqTy (Ppc.gqr (toPpc s) (fld w 17 19)) load = t at ht
  have hb : ((addWithCarry (t - 1#32) 4294967292#32 true).2.2.2.1 = false) = (Ppc.qsize t.toNat = 0) := by
    obtain ⟨n, hn, rfl⟩ : ∃ n, n < 8 ∧ t = BitVec.ofNat 32 n := ⟨t.toNat, ht, by simp⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  cases load <;> by_cases hu : fld w 0 5 % 2 = 1 <;> by_cases h0 : fld w 11 15 = 0 <;>
    simp only [psqTy, Bool.false_eq_true, if_false, if_true] at ht' <;>
    simp [psqAddr, eaQ, ldA0, ldg, lsl0, hu, h0, hg, psqEa, rA, ht', hb]

theorem or_hi (z : W) : (z ||| 2147483648#32).ult 25165824#32 = false := by
  have : 2^31 ≤ (z ||| 2147483648#32).toNat := by rw [BitVec.toNat_or]; exact Nat.right_le_or
  unfold BitVec.ult; rw [decide_eq_false_iff_not]
  have : (25165824#32).toNat = 25165824 := rfl
  omega

theorem psqGuard_hs (t : State) (h8 : t.r (.reg x8) = 0 ∨ t.r (.reg x8) = 0x80000000) :
    Cond.hs.holds (execAll psqGuard t) = (!isRam (t.r (.reg x1)) || decide (t.r (.reg x8) ≠ 0)) := by
  have hc0 := sub_c (t.r (.reg x1) ^^^ 2147483648#32) 0x01800000#32
  have hc1 := sub_c ((t.r (.reg x1) ^^^ 2147483648#32) ||| 2147483648#32) 0x01800000#32
  rw [or_hi] at hc1
  simp at hc0 hc1
  rcases h8 with h | h <;> simp [psqGuard, isRam, lsl0, h, hc0, hc1, BitVec.ult]

theorem rd_lsr24 (m : Mem) (a : W) : Mem.read32 m a >>> 24 = (Mem.read8 m a).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Mem.read32, Mem.read8, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth] <;> simp

theorem rd_lsr16 (m : Mem) (a : W) : Mem.read32 m a >>> 16 = (Mem.read16 m a).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Mem.read32, Mem.read16, BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth] <;> simp

theorem rd_asr24 (m : Mem) (a : W) : (Mem.read32 m a).sshiftRight 24 = (Mem.read8 m a).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Mem.read32, Mem.read8, BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last] <;> simp

theorem rd_asr16 (m : Mem) (a : W) : (Mem.read32 m a).sshiftRight 16 = (Mem.read16 m a).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Mem.read32, Mem.read16, BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last] <;> simp

theorem pow2_neg (b : W) (hb : b.toNat < 64) :
    (127#32 - (b <<< 26).sshiftRight 26) <<< 23 = Fp.pow2S (-(Fp.scaleOf b.toNat)) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 64 ∧ b = BitVec.ofNat 32 n := ⟨b.toNat, hb, by simp⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem pow2_pos (b : W) (hb : b.toNat < 64) :
    (127#32 + (b <<< 26).sshiftRight 26) <<< 23 = Fp.pow2S (Fp.scaleOf b.toNat) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 64 ∧ b = BitVec.ofNat 32 n := ⟨b.toNat, hb, by simp⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem ty_cases (v : W) (hv : v.toNat < 8) (hq : Ppc.qsize v.toNat ≠ 0) :
    v = 0#32 ∨ v = 4#32 ∨ v = 5#32 ∨ v = 6#32 ∨ v = 7#32 := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 8 ∧ v = BitVec.ofNat 32 n := ⟨v.toNat, hv, by simp⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Ppc.qsize]

end Proof
