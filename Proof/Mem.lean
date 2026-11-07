import Proof.Ops

/-! Editable. Translations of guest memory accesses, and the per-instruction contract. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

/-- The code for one guest instruction is correct: `pre` keeps the guest view; a taken
guard means the guest needs its environment; otherwise the body simulates the guest. -/
structure TrOk (w : W) (t : Tr) : Prop where
  view : ∀ s, toPpc (execAll t.pre s) = toPpc s
  stop : ∀ c s, t.guard = some c → c.holds (execAll t.pre s) = true →
    Ppc.exec w (toPpc s) = (toPpc s).external
  go : ∀ s, (∀ c, t.guard = some c → c.holds (execAll t.pre s) = false) →
    toPpc (execAll t.body (execAll t.pre s)) = Ppc.exec w (toPpc s)

theorem ramCheck_hs (s : State) :
    Cond.hs.holds (execAll ramCheck s) = !isRam (s.r (.reg x1)) := by
  generalize ha : s.r (.reg x1) = a
  have hc := sub_c (a ^^^ 2147483648#32) 0x01800000#32
  simp at hc
  simp [ramCheck, isRam, ha, lsl0, hc, BitVec.ult]

theorem ramCheck_view (s : State) : toPpc (execAll ramCheck s) = toPpc s := by
  simp [ramCheck, lsl0]

theorem memTr_ok (w : W) (ea body : List Instr)
    (hv : ∀ s, toPpc (execAll ea s) = toPpc s)
    (hs : ∀ s, isRam ((execAll ea s).r (.reg x1)) = false → Ppc.exec w (toPpc s) = (toPpc s).external)
    (hg : ∀ s, isRam ((execAll ea s).r (.reg x1)) = true →
      toPpc (execAll body (execAll ramCheck (execAll ea s))) = Ppc.exec w (toPpc s)) :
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
    (he : ∀ s, Ppc.exec w (toPpc s) = Ppc.fpMem (toPpc s) kind upd (rD w) (rA w) ((execAll ea s).r (.reg x1))) :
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
    (he : ∀ s, Ppc.exec w s = Ppc.fpMem s kind upd (rD w) (rA w)
      ((if upd || fld w 11 15 ≠ 0 then s.gpr (rA w) else 0) + Ppc.simm w)) : TrOk w t := by
  apply fpMem_ok w _ kind upd t h
  · intro s; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, rA, h0]
  · intro s; rw [he]; congr 1; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, rA, h0]

theorem fpMemX_ok (w : W) (kind : Nat) (upd : Bool) (t : Tr)
    (h : fpMemOp (eaX w upd) w kind upd = some t)
    (he : ∀ s, Ppc.exec w s = Ppc.fpMem s kind upd (rD w) (rA w)
      ((if upd || fld w 11 15 ≠ 0 then s.gpr (rA w) else 0) + s.gpr (rB w))) : TrOk w t := by
  apply fpMem_ok w _ kind upd t h
  · intro s; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaX, ldA0, ldg, rA, rB, h0]
  · intro s; rw [he]; congr 1; cases upd <;> by_cases h0 : fld w 11 15 = 0 <;> simp [eaX, ldA0, ldg, rA, rB, h0]


theorem imm4 (k : Nat) (hk : k < 32) : (BitVec.ofNat 12 (4 * k)).setWidth 32 <<< 0 = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem stmw_run (d n : Nat) (hn : n ≤ 32) (s : State) :
    (execAll ((List.range n).flatMap (stmwStep d)) s).ctx = s.ctx ∧
    (execAll ((List.range n).flatMap (stmwStep d)) s).r (.reg x1) = s.r (.reg x1) ∧
    (execAll ((List.range n).flatMap (stmwStep d)) s).mem =
      (List.range n).foldl (fun m k => Mem.write32 m (s.r (.reg x1) + BitVec.ofNat 32 (4 * k))
        ((toPpc s).gpr (Ppc.reg (d + k)))) s.mem := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, execAll_append, List.foldl_append]
    generalize execAll ((List.range n).flatMap (stmwStep d)) s = t at h1 h2 h3
    have hg : ∀ i, t.ctx (gslot i) = (toPpc s).gpr i := fun i => by rw [h1]; simp
    simp only [List.flatMap_singleton, List.foldl_cons, List.foldl_nil, stmwStep, ldg]
    simp only [mem_toPpc] at h3
    simp [hg, h1, h2, h3, imm4 n (by omega), store32]

theorem lmw_run (d n : Nat) (hn : n ≤ 32) (s : State) :
    toPpc (execAll ((List.range n).flatMap (lmwStep d)) s) =
      (List.range n).foldl (fun t k => t.setGpr (Ppc.reg (d + k))
        (Mem.read32 s.mem (s.r (.reg x1) + BitVec.ofNat 32 (4 * k)))) (toPpc s) ∧
    (execAll ((List.range n).flatMap (lmwStep d)) s).r (.reg x1) = s.r (.reg x1) ∧
    (execAll ((List.range n).flatMap (lmwStep d)) s).mem = s.mem := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, execAll_append, List.foldl_append]
    generalize execAll ((List.range n).flatMap (lmwStep d)) s = t at h1 h2 h3
    simp only [List.flatMap_singleton, List.foldl_cons, List.foldl_nil, lmwStep, stg]
    rw [← h1]
    simp only [mem_toPpc] at h3
    simp [h2, h3, imm4 n (by omega), load32]


theorem eaD_x1 (w : W) (s : State) :
    (execAll (eaD w false) s).r (.reg x1) =
      (if fld w 11 15 = 0 then 0 else (toPpc s).gpr (rA w)) + Ppc.simm w := by
  by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, rA, h0]

theorem eaD_view (w : W) (s : State) : toPpc (execAll (eaD w false) s) = toPpc s := by
  by_cases h0 : fld w 11 15 = 0 <;> simp [eaD, ldA0, ldg, h0]

theorem stmw_ok (w : W) (hop : fld w 0 5 = 47) :
    TrOk w (memTr (eaD w false) (multiple stmwStep w ++ advance)) := by
  apply memTr_ok w _ _ (eaD_view w)
  · intro s hr; rw [eaD_x1] at hr
    simp only [Ppc.exec, hop]; by_cases h0 : fld w 11 15 = 0 <;> simp_all [rA]
  · intro s hr; rw [eaD_x1] at hr
    rw [execAll_append]
    generalize hs1 : execAll ramCheck (execAll (eaD w false) s) = s1
    have v1 : toPpc s1 = toPpc s := by rw [← hs1, ramCheck_view, eaD_view]
    have a1 : s1.r (.reg x1) = (if fld w 11 15 = 0 then 0 else (toPpc s).gpr (rA w)) + Ppc.simm w := by
      rw [← hs1, ramCheck_x1, eaD_x1]
    obtain ⟨c1, -, c3⟩ := stmw_run (fld w 6 10) (32 - fld w 6 10) (by omega) s1
    unfold multiple
    generalize execAll ((List.range (32 - fld w 6 10)).flatMap (stmwStep (fld w 6 10))) s1 = X at c1 c3
    have hX : toPpc X = { toPpc s with mem := X.mem } := by
      rw [← v1, ← toPpc_mem]; exact toPpc_ext c1 rfl
    simp only [mem_toPpc, v1, a1] at c3
    simp only [Ppc.exec, hop]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [advance, rA, rD, Ppc.State.next]

theorem lmw_ok (w : W) (hop : fld w 0 5 = 46) :
    TrOk w (memTr (eaD w false) (multiple lmwStep w ++ advance)) := by
  apply memTr_ok w _ _ (eaD_view w)
  · intro s hr; rw [eaD_x1] at hr
    simp only [Ppc.exec, hop]; by_cases h0 : fld w 11 15 = 0 <;> simp_all [rA]
  · intro s hr; rw [eaD_x1] at hr
    rw [execAll_append]
    generalize hs1 : execAll ramCheck (execAll (eaD w false) s) = s1
    have v1 : toPpc s1 = toPpc s := by rw [← hs1, ramCheck_view, eaD_view]
    have a1 : s1.r (.reg x1) = (if fld w 11 15 = 0 then 0 else (toPpc s).gpr (rA w)) + Ppc.simm w := by
      rw [← hs1, ramCheck_x1, eaD_x1]
    obtain ⟨c1, -, c3⟩ := lmw_run (fld w 6 10) (32 - fld w 6 10) (by omega) s1
    unfold multiple
    generalize execAll ((List.range (32 - fld w 6 10)).flatMap (lmwStep (fld w 6 10))) s1 = X at c1 c3
    simp only [mem_toPpc, v1, a1] at c1
    simp only [Ppc.exec, hop]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [advance, rA, rD, Ppc.State.next]

/-! `dcbz`. -/

theorem zero_fold (m : Mem) (e : W) (n : Nat) (hn : n ≤ 8) :
    (List.range n).foldl (fun m k => Mem.write32 m (e + BitVec.ofNat 32 (4 * k)) 0) m =
      fun x => if (x - e).toNat < 4 * n then 0 else m x := by
  induction n with
  | zero => funext x; simp [List.range_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    funext x
    have hx : x = e + (x - e) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
    generalize x - e = d at hx
    subst hx
    have hs : e + d - e = d := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have c : ∀ j : Nat, j < 4 → (e + d = e + BitVec.ofNat 32 (4 * n) + BitVec.ofNat 32 j ↔ d.toNat = 4 * n + j) := by
      intro j hj
      rw [BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.toNat_inj]
      simp; omega
    have c0 : (e + d = e + BitVec.ofNat 32 (4 * n)) ↔ d.toNat = 4 * n := by
      have := c 0 (by omega); simpa using this
    simp only [List.foldl_cons, List.foldl_nil, Mem.write32, Mem.write8, hs]
    have c1 := c 1 (by omega); have c2 := c 2 (by omega); have c3 := c 3 (by omega)
    simp only [BitVec.ofNat_eq_ofNat] at c1 c2 c3
    by_cases h0 : d.toNat = 4 * n <;> by_cases h1 : d.toNat = 4 * n + 1 <;>
    by_cases h2 : d.toNat = 4 * n + 2 <;> by_cases h3 : d.toNat = 4 * n + 3 <;>
    simp [c0, c1, c2, c3, h0, h1, h2, h3, hs] <;> (try omega) <;>
    (split <;> split <;> (first | rfl | omega))

theorem storeZ (m : Mem) (a : W) : storeLE .w m a 0#32 = Mem.write32 m a 0#32 := by
  rw [← store32]; rfl

theorem zero_run (n : Nat) (hn : n ≤ 8) (s : State) :
    (execAll ((List.range n).flatMap fun k => [.addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false, .strG .w .zr x2]) s).ctx = s.ctx ∧
    (execAll ((List.range n).flatMap fun k => [.addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false, .strG .w .zr x2]) s).r (.reg x1) = s.r (.reg x1) ∧
    (execAll ((List.range n).flatMap fun k => [.addImm x2 x1 (BitVec.ofNat 12 (4 * k)) false, .strG .w .zr x2]) s).mem =
      (List.range n).foldl (fun m k => Mem.write32 m (s.r (.reg x1) + BitVec.ofNat 32 (4 * k)) 0) s.mem := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, execAll_append, List.foldl_append]
    generalize execAll ((List.range n).flatMap _) s = t at h1 h2 h3
    simp only [mem_toPpc] at h3
    simp [h1, h2, h3, imm4 n (by omega), storeZ]

theorem eaLine_x1 (w : W) (s : State) :
    (execAll (eaLine w) s).r (.reg x1) =
      ((if fld w 11 15 = 0 then 0 else (toPpc s).gpr (rA w)) + (toPpc s).gpr (rB w)) &&& ~~~31 := by
  by_cases h0 : fld w 11 15 = 0 <;> simp [eaLine, eaX, ldA0, ldg, rA, rB, h0, lsl0]

theorem eaLine_view (w : W) (s : State) : toPpc (execAll (eaLine w) s) = toPpc s := by
  by_cases h0 : fld w 11 15 = 0 <;> simp [eaLine, eaX, ldA0, ldg, h0, lsl0]

theorem dcbz_ok (w : W) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 1014) :
    TrOk w (memTr (eaLine w) (zeroLine ++ advance)) := by
  apply memTr_ok w _ _ (eaLine_view w)
  · intro s hr; rw [eaLine_x1] at hr
    simp only [Ppc.exec, hop, fld_22_30, fld_21_21, hx]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [rA, rB, Ppc.arith, Ppc.logical, Ppc.State.external]
  · intro s hr; rw [eaLine_x1] at hr
    rw [execAll_append]
    generalize hs1 : execAll ramCheck (execAll (eaLine w) s) = s1
    have v1 : toPpc s1 = toPpc s := by rw [← hs1, ramCheck_view, eaLine_view]
    have a1 : s1.r (.reg x1) = ((if fld w 11 15 = 0 then 0 else (toPpc s).gpr (rA w)) + (toPpc s).gpr (rB w)) &&& ~~~31 := by
      rw [← hs1, ramCheck_x1, eaLine_x1]
    obtain ⟨c1, -, c3⟩ := zero_run 8 (by omega) s1
    unfold zeroLine
    generalize execAll ((List.range 8).flatMap _) s1 = X at c1 c3
    have hX : toPpc X = { toPpc s with mem := X.mem } := by
      rw [← v1, ← toPpc_mem]; exact toPpc_ext c1 rfl
    rw [zero_fold _ _ _ (by omega)] at c3
    simp only [mem_toPpc, v1, a1] at c3
    simp only [Ppc.exec, hop, fld_22_30, fld_21_21, hx]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [advance, rA, rB, rD, Ppc.State.next, Ppc.arith, Ppc.logical]


/-- X-form loads. -/
theorem memOp31L_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t)
    (hc : fld w 21 30 ∉ [151, 183, 215, 247, 407, 439, 918, 662] ++ [535, 567, 599, 631, 663, 695, 727, 759, 983, 1014]) : TrOk w t := by
  simp only [memOp, hop] at h
  split at h <;> rename_i hx <;> (try simp at h) <;> (try (simp [hx] at hc; done)) <;>
  simp only [loadOp, storeOp, loadVal, storeVal, bind, Option.bind, pure, Option.some.injEq] at h <;> subst h <;>
  apply memTr_ok <;> intro s <;>
  (try intro hr) <;> (try simp only [Ppc.exec, hop, fld_22_30, fld_21_21, hx]) <;>
  by_cases h0 : fld w 11 15 = 0 <;>
  simp_all [Ppc.arith, Ppc.logical, eaX, ldA0, ldg, stg, rA, rB, rD, ramCheck, lsl0, advance, Ppc.State.next,
    Ppc.State.external, lhz_eq', lha_eq', lhbrx_eq, lwbrx_eq, sth_bytes, sthbrx_eq, stwbrx_eq, bswap32_bswap32]

/-- X-form stores. -/
theorem memOp31S_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t)
    (hc : fld w 21 30 ∈ [151, 183, 215, 247, 407, 439, 918, 662]) : TrOk w t := by
  simp only [memOp, hop] at h
  split at h <;> rename_i hx <;> (try simp at h) <;> (try (simp [hx] at hc; done)) <;>
  simp only [loadOp, storeOp, loadVal, storeVal, bind, Option.bind, pure, Option.some.injEq] at h <;> subst h <;>
  apply memTr_ok <;> intro s <;>
  (try intro hr) <;> (try simp only [Ppc.exec, hop, fld_22_30, fld_21_21, hx]) <;>
  by_cases h0 : fld w 11 15 = 0 <;>
  simp_all [Ppc.arith, Ppc.logical, eaX, ldA0, ldg, stg, rA, rB, rD, ramCheck, lsl0, advance, Ppc.State.next,
    Ppc.State.external, lhz_eq', lha_eq', lhbrx_eq, lwbrx_eq, sth_bytes, sthbrx_eq, stwbrx_eq, bswap32_bswap32]

/-- X-form floating-point loads and stores. -/
theorem memOp31F_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t)
    (hc : fld w 21 30 ∈ [535, 567, 599, 631, 663, 695, 727, 759, 983]) : TrOk w t := by
  simp only [memOp, hop] at h
  split at h <;> rename_i hx <;> (try simp at h) <;> (try (simp [hx] at hc; done)) <;>
  apply fpMemX_ok w _ _ t h <;> intro s <;> simp only [Ppc.exec, hop, fld_22_30, fld_21_21, hx] <;>
  by_cases h0 : fld w 11 15 = 0 <;> simp [h0, rA, rB, rD, Ppc.arith, Ppc.logical]

theorem memOp31_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t) : TrOk w t := by
  by_cases hz : fld w 21 30 = 1014
  · simp only [memOp, hop, hz, Option.some.injEq] at h; subst h; exact dcbz_ok w hop hz
  by_cases hf : fld w 21 30 ∈ [535, 567, 599, 631, 663, 695, 727, 759, 983]
  · exact memOp31F_ok w hop t h hf
  by_cases hc : fld w 21 30 ∈ [151, 183, 215, 247, 407, 439, 918, 662]
  · exact memOp31S_ok w hop t h hc
  · exact memOp31L_ok w hop t h (by simp only [List.mem_append, not_or]; simp_all)

end Proof
