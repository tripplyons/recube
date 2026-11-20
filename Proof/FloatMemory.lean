import Proof.Contract

/-! Floating-point loads and stores: 64-bit accesses, and the `lfs` and `stfs`
conversions between binary32 and binary64. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

theorem loadLE64_split (m : Mem) (a : W) : loadLE64 m a = loadLE .w m (a + 4) ++ loadLE .w m a := by
  have h4 : ∀ k : W, a + 4 + k = a + (4 + k) := fun k => BitVec.add_assoc _ _ _
  simp only [loadLE64, loadLE, h4]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_append] <;> simp

theorem lo32_append (x y : W) : (x ++ y).extractLsb' 0 32 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
theorem hi32_append (x y : W) : (x ++ y).extractLsb' 32 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega]

theorem load64 (m : Mem) (a : W) : bswap64 (loadLE64 m a) = Mem.read64 m a := by
  rw [loadLE64_split, bswap64, lo32_append, hi32_append, load32, load32]; rfl

theorem bswap64_byte (v : BitVec 64) (k : Nat) (hk : k < 8) :
    (bswap64 v).extractLsb' (8 * k) 8 = v.extractLsb' (56 - 8 * k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [bswap64, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem store64 (m : Mem) (a : W) (v : BitVec 64) : storeLE64 m a (bswap64 v) = Mem.write64 m a v := by
  have h4 : ∀ k : W, a + 4 + k = a + (4 + k) := fun k => BitVec.add_assoc _ _ _
  simp only [storeLE64, Mem.write64, Mem.write32, h4, List.range, List.range.loop, List.foldl]
  rw [bswap64_byte v 0 (by decide), bswap64_byte v 1 (by decide), bswap64_byte v 2 (by decide), bswap64_byte v 3 (by decide), bswap64_byte v 4 (by decide), bswap64_byte v 5 (by decide), bswap64_byte v 6 (by decide), bswap64_byte v 7 (by decide)]
  have e : ∀ k : Nat, ∀ h : k + 8 ≤ 32, (v.extractLsb' 32 32).extractLsb' k 8 = v.extractLsb' (32 + k) 8 := by
    intro k h; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj, show k + j < 32 by omega, show 32 + (k + j) = 32 + k + j by omega]
  have e0 : ∀ k : Nat, ∀ h : k + 8 ≤ 32, (v.extractLsb' 0 32).extractLsb' k 8 = v.extractLsb' k 8 := by
    intro k h; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]; omega
  simp [e, e0]


theorem nanS_ult (x : W) : (2139095040#32).ult (x &&& 2147483647#32) = Fp.isNaNS x := by
  have h1 : (x &&& 2147483647#32).toNat = x.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  have h2 : (x >>> 23).toNat = x.toNat / 2 ^ 23 := by simp [Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [BitVec.ult, h1, Fp.isNaNS, h2]
  by_cases h : 2139095040 < x.toNat % 2 ^ 31
  · simp [h]; omega
  · simp [h]; omega

theorem nanS_bits (x : W) :
    9218868437227405312#64 ||| 4503599090499584#64 &&& x.setWidth 64 <<< 29 |||
      9223372036854775808#64 &&& x.setWidth 64 <<< 32 =
    x.extractLsb' 31 1 ++ (0x7FF : BitVec 11) ++ x.extractLsb' 0 23 ++ (0 : BitVec 29) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem lfs_eq (x : W) :
    (if (addWithCarry (x &&& 2147483647#32) 2155872255#32 true).2.2.2.1 = true ∧
        (addWithCarry (x &&& 2147483647#32) 2155872255#32 true).2.2.1 = false then
      9218868437227405312#64 ||| 4503599090499584#64 &&& x.setWidth 64 <<< 29 |||
        9223372036854775808#64 &&& x.setWidth 64 <<< 32
    else Fp.ofS x) = Fp.loadS x := by
  have hc := sub_gt_u (x &&& 2147483647#32) 2139095040#32
  have hn : ~~~(2139095040#32) = 2155872255#32 := by decide
  rw [hn, nanS_ult] at hc
  rw [Fp.loadS, nanS_bits, ← hc]
  cases (addWithCarry (x &&& 2147483647#32) 2155872255#32 true).2.2.2.1 <;>
    cases (addWithCarry (x &&& 2147483647#32) 2155872255#32 true).2.2.1 <;> simp

theorem stfs_sel (x : Fp.D) :
    (x >>> 32).setWidth 32 &&& 3221225472#32 ||| (x >>> 29).setWidth 32 &&& 1073741823#32 =
      x.extractLsb' 62 2 ++ x.extractLsb' 29 30 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem stfs_exp (x : Fp.D) : (896#32).ult ((x >>> 52).setWidth 32 &&& 2047#32) = decide (896 < (x >>> 52).toNat % 2048) := by
  have h1 : ((x >>> 52).setWidth 32 &&& 2047#32).toNat = (x >>> 52).toNat % 2 ^ 11 := by
    rw [BitVec.toNat_and, show (2047#32).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 11,
      BitVec.toNat_setWidth]
    have : (x >>> 52).toNat < 2 ^ 12 := by
      simp [Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
    omega
  simp [BitVec.ult, h1]

theorem stfs_zero (x : Fp.D) : (x <<< 1 = 0#64) = (x.toNat % 2 ^ 63 = 0) := by
  have := x.isLt
  apply propext; rw [← BitVec.toNat_inj]; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega


theorem stfs_eq (x : Fp.D) :
    (if x <<< 1 = 0#64 then
      (x >>> 32).setWidth 32 &&& 3221225472#32 ||| (x >>> 29).setWidth 32 &&& 1073741823#32
    else if (addWithCarry ((x >>> 52).setWidth 32 &&& 2047#32) 4294966399#32 true).2.2.2.1 = true ∧
        (addWithCarry ((x >>> 52).setWidth 32 &&& 2047#32) 4294966399#32 true).2.2.1 = false then
      (x >>> 32).setWidth 32 &&& 3221225472#32 ||| (x >>> 29).setWidth 32 &&& 1073741823#32
    else Fp.toS x) = Fp.storeS x := by
  have hc := sub_gt_u ((x >>> 52).setWidth 32 &&& 2047#32) 896#32
  have hn : ~~~(896#32) = 4294966399#32 := by decide
  rw [hn, stfs_exp] at hc
  rw [Fp.storeS, stfs_sel]; simp only [stfs_zero]
  revert hc
  cases (addWithCarry ((x >>> 52).setWidth 32 &&& 2047#32) 4294966399#32 true).2.2.2.1 <;>
    cases (addWithCarry ((x >>> 52).setWidth 32 &&& 2047#32) 4294966399#32 true).2.2.1 <;>
    by_cases h1 : 896 < (x >>> 52).toNat % 2048 <;> by_cases h2 : x.toNat % 2 ^ 63 = 0 <;> simp [h1, h2] <;>
    first | (intro a b; exact absurd a (Nat.not_le.mpr b)) | (intro a b; exact absurd a (Nat.not_lt.mpr b))

theorem ramCheck_x1 (s : State) : (execAll ramCheck s).r (.reg x1) = s.r (.reg x1) := by
  simp [ramCheck, lsl0]

theorem fpBody_ok (w : W) (kind : Nat) (upd : Bool) (body : List Instr)
    (h : fpBody w kind upd = some body) (s : State) (e : W)
    (he : s.r (.reg x1) = e) (hr : isRam e = true) :
    toPpc (execAll body s) = Ppc.fpMem (toPpc s) kind upd (rD w) (rA w) e := by
  unfold fpBody at h
  cases upd <;> simp only [Bool.false_eq_true, if_true, if_false, List.nil_append] at h <;>
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp only [Ppc.fpMem, hr, Bool.not_true, if_false] <;> simp [lfsVal, stfsVal, ldF, stF, stF1, he, stg, advance, lsl0, Ppc.State.next, Ppc.State.setPs0,
      Ppc.State.setPs, load64, store64, load32, store32, LogOp.apply64, Shift.apply64, LogOp.setsFlags, lfs_eq, stfs_eq, sw_sw] <;>
    first | done | (simp [BitVec.setWidth_eq_extractLsb']; done)


theorem fpMem_ok (w : W) (ea : List Instr) (kind : Nat) (upd : Bool) (t : Tr)
    (h : fpMemOp ea w kind upd = some t)
    (hv : ∀ s, toPpc (execAll ea s) = toPpc s)
    (he : ∀ s, Ppc.execCore w (toPpc s) = Ppc.fpMem (toPpc s) kind upd (rD w) (rA w) ((execAll ea s).r (.reg x1))) :
    TrOk w t := by
  unfold fpMemOp at h
  cases hb : fpBody w kind upd with
  | none => simp [hb] at h
  | some body =>
    simp only [hb, Option.map_some, Option.some.injEq] at h; subst h
    apply memTr_ok w ea body hv
    · intro s hr; rw [he s]; simp [Ppc.fpMem, hr]
    · intro s hr
      rw [fpBody_ok w kind upd body hb _ _ (ramCheck_x1 _) hr, ramCheck_view, hv, he s]

theorem fpMemD_ok (w : W) (kind : Nat) (upd : Bool) (t : Tr)
    (h : fpMemOp (eaD w upd) w kind upd = some t)
    (he : ∀ s, Ppc.execCore w s = Ppc.fpMem s kind upd (rD w) (rA w)
      ((if upd || fld w 11 15 ≠ 0 then s.gpr (rA w) else 0) + Ppc.simm w)) : TrOk w t := by
  apply fpMem_ok w _ kind upd t h
  · intro s; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, rA, h0]
  · intro s; rw [he]; congr 1; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, rA, h0]

theorem fpMemX_ok (w : W) (kind : Nat) (upd : Bool) (t : Tr)
    (h : fpMemOp (eaX w upd) w kind upd = some t)
    (he : ∀ s, Ppc.execCore w s = Ppc.fpMem s kind upd (rD w) (rA w)
      ((if upd || fld w 11 15 ≠ 0 then s.gpr (rA w) else 0) + s.gpr (rB w))) : TrOk w t := by
  apply fpMem_ok w _ kind upd t h
  · intro s; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaX, ldA0, ldg, rA, rB, h0]
  · intro s; rw [he]; congr 1; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaX, ldA0, ldg, rA, rB, h0]

end Proof
