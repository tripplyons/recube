import Proof.Exec

/-! The shared integer sequences of `Impl.Integer` and `Impl.Branch`: condition register
compares, branch conditions, CR logic, rotates, multiply high, and shifts. -/
namespace Proof
open Spec Arm Impl Lemmas

/-! ## Condition register compares -/

theorem toPpc_ext {t u : State} (h1 : t.ctx = u.ctx) (h2 : t.mem = u.mem) : toPpc t = toPpc u := by
  simp only [toPpc, h1, h2]

theorem sub_gt_s (a b : W) :
    (!(addWithCarry a (~~~b) true).2.2.1 &&
      ((addWithCarry a (~~~b) true).2.1 == (addWithCarry a (~~~b) true).2.2.2.2)) = b.slt a := by
  have h1 := sub_n_ne_v a b
  have h2 := sub_z a b
  revert h1 h2
  generalize (addWithCarry a (~~~b) true).2.1 = n
  generalize (addWithCarry a (~~~b) true).2.2.1 = z
  generalize (addWithCarry a (~~~b) true).2.2.2.2 = v
  intro h1 h2; subst h2
  have e : (n == v) = !(n != v) := by cases n <;> cases v <;> rfl
  rw [e, h1]
  have := @BitVec.toInt_inj 32 a b
  simp only [BitVec.slt]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : a.toInt < b.toInt <;> by_cases h3 : b.toInt < a.toInt <;> simp [h1, h2, h3] <;> first | omega | exact h1 (this.mp (by omega))

theorem sub_gt_u (a b : W) :
    ((addWithCarry a (~~~b) true).2.2.2.1 && !(addWithCarry a (~~~b) true).2.2.1) = b.ult a := by
  rw [sub_c, sub_z]
  have := @BitVec.toNat_inj 32 a b
  simp only [BitVec.ult]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : a.toNat < b.toNat <;> by_cases h3 : b.toNat < a.toNat <;> simp [h1, h2, h3] <;> first | omega | exact h1 (this.mp (by omega))

/-- The CR value a compare of `A` and `B` into field `f` produces. -/
def cmpCr (t : Ppc.State) (f : Nat) (sg : Bool) (A B : W) : W :=
  Ppc.setCrField t.cr f (Ppc.crValue (if sg then A.slt B else A.ult B) (if sg then B.slt A else B.ult A)
    (decide (A = B)) t.so)

theorem bfm_cr4 (dst v : W) (f : Nat) :
    (dst &&& ~~~(bfMasks ((32 - (28 - 4 * f)) % 32) 3).2 |||
      (dst &&& ~~~(bfMasks ((32 - (28 - 4 * f)) % 32) 3).1 |||
        v.rotateRight ((32 - (28 - 4 * f)) % 32) &&& (bfMasks ((32 - (28 - 4 * f)) % 32) 3).1) &&&
      (bfMasks ((32 - (28 - 4 * f)) % 32) 3).2) =
    (dst &&& ~~~(15#32 <<< (28 - 4 * f)) ||| (v &&& 15#32) <<< (28 - 4 * f)) := by
  have hsh : 28 - 4 * f = 28 ∨ 28 - 4 * f = 24 ∨ 28 - 4 * f = 20 ∨ 28 - 4 * f = 16 ∨
      28 - 4 * f = 12 ∨ 28 - 4 * f = 8 ∨ 28 - 4 * f = 4 ∨ 28 - 4 * f = 0 := by omega
  rcases hsh with h | h | h | h | h | h | h | h <;> rw [h] <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [bfMasks]

theorem crBits_eq (a b c d : Bool) :
    ((if d then 1#32 else 0#32) ||| (if c then 1#32 else 0#32) <<< 1 |||
      ((if b then 1#32 else 0#32) ||| (if a then 1#32 else 0#32) <<< 1) <<< 2) =
    Ppc.crValue a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem crTail_ctx (f : Nat) (sg : Bool) (s : State) :
    (execAll (crTail f sg) s).ctx = (setCtx s slotCR (Ppc.setCrField (toPpc s).cr f
      (Ppc.crValue ((if sg then Cond.lt else Cond.lo).holds s) ((if sg then Cond.gt else Cond.hi).holds s)
        s.z (toPpc s).so))).ctx := by
  cases sg <;> simp [crTail, Ppc.setCrField, Ppc.State.so] <;>
  · rw [← BitVec.rotateRight_mod_eq_rotateRight, bfm_cr4]
    congr 2; congr 2; congr 1
    cases s.n <;> cases s.z <;> cases s.c <;> cases s.v <;> cases ((toPpc s).xer[31]) <;> decide

theorem crTail_mem (f : Nat) (sg : Bool) (s : State) : (execAll (crTail f sg) s).mem = s.mem := by
  cases sg <;> simp [crTail]

@[simp] theorem crCompare_ctx (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    (execAll (crCompare f sg a b) s).ctx = (setCtx s slotCR (cmpCr (toPpc s) f sg (s.r (.reg a)) (s.r b))).ctx := by
  simp only [crCompare, execAll_cons, exec_subReg, Option.getD_some, if_true, w_zr, AShift.toShift,
    Shift.apply, Fin.val_zero, BitVec.shiftLeft_zero]
  rw [crTail_ctx]
  simp only [toPpc_flags, flags_z, cmpCr]
  cases sg <;> simp only [Cond.holds, flags_n, flags_z, flags_c, flags_v, Bool.false_eq_true, if_false, if_true]
  · rw [sub_gt_u, sub_c, sub_z, Bool.not_not]; rfl
  · rw [sub_gt_s, sub_n_ne_v, sub_z]; rfl

@[simp] theorem crCompare_mem (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    (execAll (crCompare f sg a b) s).mem = s.mem := by
  simp only [crCompare, execAll_cons, exec_subReg, Option.getD_some, if_true, w_zr]
  rw [crTail_mem]; rfl

@[simp] theorem toPpc_crCompare (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    toPpc (execAll (crCompare f sg a b) s) = { toPpc s with cr := cmpCr (toPpc s) f sg (s.r (.reg a)) (s.r b) } := by
  rw [← toPpc_setCtx_cr]; exact toPpc_ext (crCompare_ctx ..) (crCompare_mem ..)

@[simp] theorem cmpSigned_eq (t : Ppc.State) (f : Nat) (a b : W) :
    Ppc.cmpSigned t f a b = { t with cr := cmpCr t f true a b } := by cases t <;> rfl
@[simp] theorem cmpUnsigned_eq (t : Ppc.State) (f : Nat) (a b : W) :
    Ppc.cmpUnsigned t f a b = { t with cr := cmpCr t f false a b } := by cases t <;> rfl
@[simp] theorem cr0_eq (t : Ppc.State) (r : W) : Ppc.cr0 t r = { t with cr := cmpCr t 0 true r 0 } := by cases t <;> rfl

/-! ## Branches -/

@[simp] theorem cmp0_z (a : W) : (addWithCarry a 4294967295#32 true).2.2.1 = decide (a = 0) := by
  have := sub_z a 0; simpa using this

@[simp] theorem and_bit_eq_zero' (v : W) (k : Nat) :
    decide ((v &&& (1#32 <<< k)) = 0#32) = !v.getLsbD k := by
  by_cases hk : k < 32
  · exact and_bit_eq_zero v k hk
  · have : (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; omega
    rw [this, BitVec.getLsbD_of_ge v k (by omega)]; simp

@[simp] theorem branch_ok (bo bi : Nat) (lk : Bool) (t : State) :
    toPpc (execAll (branch bo bi lk) t) =
      let r := Ppc.branchCond (toPpc t) bo bi
      let s' := if lk then { r.1 with lr := t.r (.reg x3) + 4 } else r.1
      { s' with pc := if r.2 then t.r (.reg x6) else t.r (.reg x3) + 4 } := by
  by_cases h4 : bo &&& 4 = 0 <;> by_cases h16 : bo &&& 16 = 0 <;> by_cases h8 : bo &&& 8 = 0 <;>
    by_cases h2 : bo &&& 2 = 0 <;> cases lk <;>
    by_cases hc : (toPpc t).ctr - 1#32 = 0#32 <;> by_cases hb : (toPpc t).cr.getLsbD (31 - bi) <;>
    simp [branch, Ppc.branchCond, h4, h16, h8, h2, Ppc.crBit, hc, hb]

@[simp] theorem branchCond_pc (t : Ppc.State) (bo bi : Nat) : (Ppc.branchCond t bo bi).1.pc = t.pc := by
  simp only [Ppc.branchCond]; split <;> rfl

/-! ## Condition register logic on 0/1 values -/

def b2w (b : Bool) : W := if b then 1 else 0

@[simp] theorem shr_and_one' (v : W) (k : Nat) : (v >>> (31 - k)) &&& 1#32 = b2w (v.getLsbD (31 - k)) := by
  have := shr_and_one v (31 - k) (by omega)
  simp only [b2w]; exact this
@[simp] theorem sub31_mod (k : Nat) : (31 - k) % 32 = 31 - k := Nat.mod_eq_of_lt (by omega)
@[simp] theorem b2w_and (a b : Bool) : b2w a &&& b2w b = b2w (a && b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_or (a b : Bool) : b2w a ||| b2w b = b2w (a || b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_xor (a b : Bool) : b2w a ^^^ b2w b = b2w (a ^^ b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_xor1 (a : Bool) : b2w a ^^^ 1#32 = b2w (!a) := by cases a <;> rfl
@[simp] theorem b2w_bic (a b : Bool) : b2w a &&& ~~~b2w b = b2w (a && !b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_eq0 (a : Bool) : decide (b2w a = 0#32) = !a := by cases a <;> rfl

/-! ## Rotates -/

theorem fld_lt (w : W) (a b : Nat) : fld w a b < 2 ^ (b - a + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rotr_sub (v : W) (sh : Nat) (h : sh < 32) : v.rotateRight (32 - sh) = v.rotateLeft sh := by
  have := rotr_eq_rotl v sh h
  by_cases h0 : sh = 0
  · subst h0
    rw [← BitVec.rotateRight_mod_eq_rotateRight]; simpa using this
  · rwa [Nat.mod_eq_of_lt (by omega)] at this

@[simp] theorem rotr_fld (v : W) (w : W) : v.rotateRight (32 - fld w 16 20) = v.rotateLeft (fld w 16 20) :=
  rotr_sub v _ (fld_lt w 16 20)

/-- A rotate right by the negated count is a rotate left: `rlwnm` takes its count from a
register. The left side is the form that `simp` gives the count. -/
@[simp] theorem rotr_neg (v b : W) : v.rotateRight (4294967296 - b.toNat) = v.rotateLeft b.toNat := by
  have hlt := b.isLt
  have h : (4294967296 - b.toNat) % 32 = (32 - b.toNat % 32) % 32 := by omega
  calc v.rotateRight (4294967296 - b.toNat)
      = v.rotateRight ((4294967296 - b.toNat) % 32) := (BitVec.rotateRight_mod_eq_rotateRight ..).symm
    _ = v.rotateRight ((32 - b.toNat % 32) % 32) := by rw [h]
    _ = v.rotateLeft (b.toNat % 32) := rotr_eq_rotl v _ (Nat.mod_lt _ (by decide))
    _ = v.rotateLeft b.toNat := BitVec.rotateLeft_mod_eq_rotateLeft ..

/-! ## Multiply high -/

@[simp] theorem mulhwu' (a b : W) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (a.toNat * b.toNat) >>> 32) = BitVec.ofNat 32 (a.toNat * b.toNat / 4294967296) :=
  mulhwu_eq a b
@[simp] theorem high32' (x : Int) :
    BitVec.setWidth 32 (BitVec.ofInt 64 x >>> 32) = (BitVec.ofInt 64 x).extractLsb' 32 32 := high32 _

@[simp] theorem sshr31 (a : W) : a.sshiftRight 31 = if a.msb then BitVec.allOnes 32 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a.getLsbD 31 <;> simp


theorem fld_22_30 (w : W) : fld w 22 30 = fld w 21 30 % 512 := by
  simp only [fld, Nat.shiftRight_eq_div_pow]; omega
theorem fld_21_21 (w : W) : fld w 21 21 = fld w 21 30 / 512 := by
  simp only [fld, Nat.shiftRight_eq_div_pow]; omega

/-! ## Shifts -/

@[simp] theorem and32_eq_zero (x : W) : (x &&& 32#32 = 0#32) = (x[5] = false) := by
  apply propext; constructor
  · intro h; have := congrArg (fun v => v.getLsbD 5) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]

theorem fld_16_20_lt (w : W) : fld w 16 20 < 32 := fld_lt w 16 20
@[simp] theorem fld_16_20_mod (w : W) : fld w 16 20 % 32 = fld w 16 20 := Nat.mod_eq_of_lt (fld_16_20_lt w)
@[simp] theorem fld_16_20_ge (w : W) : (32 ≤ fld w 16 20) = False := by
  have := fld_16_20_lt w; simp; omega
theorem and_mask_eq_zero (x : W) (n : Nat) (hn : n < 32) :
    (x &&& BitVec.ofNat 32 (2 ^ n - 1) = 0#32) = (x.toNat % 2 ^ n = 0) := by
  apply propext
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  simp
theorem bfm_ca (dst v : W) (hv : v = 0#32 ∨ v = 1#32) :
    (dst &&& ~~~(bfMasks 3 0).2 |||
      (dst &&& ~~~(bfMasks 3 0).1 ||| v.rotateRight 3 &&& (bfMasks 3 0).1) &&& (bfMasks 3 0).2) =
    (dst &&& 3758096383#32 ||| v <<< 29) := by
  rcases hv with rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [bfMasks]

@[simp] theorem ite_eq_false_01 (c : Bool) :
    (if c = false then 0#32 else 1#32) = (if c = true then 1#32 else 0#32) := by
  cases c <;> rfl

@[simp] theorem ca_set (x : W) : x &&& 3758096383#32 ||| 536870912#32 = x ||| 536870912#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

@[simp] theorem bfm_ca_0 (dst : W) :
    (dst &&& ~~~(bfMasks 3 0).2 ||| dst &&& ~~~(bfMasks 3 0).1 &&& (bfMasks 3 0).2) = dst &&& 3758096383#32 := by
  simpa using bfm_ca dst 0#32 (Or.inl rfl)

@[simp] theorem bfm_ca_1 (dst : W) :
    (dst &&& ~~~(bfMasks 3 0).2 |||
      (dst &&& ~~~(bfMasks 3 0).1 ||| 536870912#32 &&& (bfMasks 3 0).1) &&& (bfMasks 3 0).2) = dst ||| 536870912#32 := by
  simpa [ca_set] using bfm_ca dst 1#32 (Or.inr rfl)

@[simp] theorem bfm_ca_ite (dst : W) (c : Bool) :
    (dst &&& ~~~(bfMasks 3 0).2 |||
      (dst &&& ~~~(bfMasks 3 0).1 ||| (if c then 1#32 else 0#32).rotateRight 3 &&& (bfMasks 3 0).1) &&& (bfMasks 3 0).2) =
    (dst &&& 3758096383#32 ||| (if c then 1#32 else 0#32) <<< 29) := by
  cases c <;> exact bfm_ca dst _ (by simp)

@[simp] theorem sbfm_h_eq (v : W) :
    ((if v[15] = true then 4294967295#32 else 0#32) &&& ~~~(bfMasks 0 15).2 |||
      v.rotateRight 0 &&& (bfMasks 0 15).1 &&& (bfMasks 0 15).2) =
    (v.extractLsb' 0 16).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  cases hv : v[15] <;> simp [bfMasks, BitVec.getElem_signExtend, BitVec.getMsbD, hv]

@[simp] theorem sbfm_b_eq (v : W) :
    ((if v[7] = true then 4294967295#32 else 0#32) &&& ~~~(bfMasks 0 7).2 |||
      v.rotateRight 0 &&& (bfMasks 0 7).1 &&& (bfMasks 0 7).2) =
    (v.extractLsb' 0 8).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  cases hv : v[7] <;> simp [bfMasks, BitVec.getElem_signExtend, BitVec.getMsbD, hv]

@[simp] theorem execAll_rotl (sh : Nat) (s : State) :
    execAll (rotl sh) s = s.w (.reg x0) ((s.r (.reg x4)).rotateLeft sh) := by
  unfold rotl
  by_cases h0 : sh % 32 = 0
  · rw [if_pos h0]; simp only [execAll_cons, execAll_nil, lsl0, exec_log, Option.getD_some, LogOp.setsFlags,
      Bool.false_eq_true, if_false, LogOp.apply, Shift.apply, Fin.val_zero, BitVec.shiftLeft_zero, BitVec.or_self]
    apply congrArg (s.w (.reg x0))
    rw [← BitVec.rotateLeft_mod_eq_rotateLeft, h0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · rw [if_neg h0]; simp only [execAll_cons, execAll_nil, exec_extr, Option.getD_some, Fin.val_ofNat]
    apply congrArg (s.w (.reg x0))
    have hsh : sh % 32 < 32 := Nat.mod_lt _ (by decide)
    have hpos : 0 < sh % 32 := Nat.pos_of_ne_zero h0
    rw [Nat.mod_eq_of_lt (by omega : 32 - sh % 32 < 32), Nat.mod_eq_of_lt (by omega : 32 - sh % 32 < 32),
      ← BitVec.rotateLeft_mod_eq_rotateLeft]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_rotateLeft]
    by_cases h1 : 32 - sh % 32 + i < 32
    · simp [h1, show i < sh % 32 by omega]
    · simp [h1, show ¬(i < sh % 32) by omega, show 32 - sh % 32 + i - 32 = i - sh % 32 by omega]

end Proof
