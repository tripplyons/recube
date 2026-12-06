import Proof.Paired

/-! Each translated instruction simulates `Spec.Ppc.execCore`, and so the
recompiled program meets `Spec.RecompCorrect`. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

/-! ## Opcode 31 -/

theorem divw_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 491) (c : List Instr) (h : tr31arith w (fld w 21 30) = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  simp only [tr31arith, hx, Option.some.injEq] at h; subst h
  simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
  by_cases hb : (toPpc s).gpr (Ppc.reg (fld w 16 20)) = 0#32 <;>
  by_cases hm : (toPpc s).gpr (Ppc.reg (fld w 11 15)) = 2147483648#32 <;>
  by_cases hm1 : (toPpc s).gpr (Ppc.reg (fld w 16 20)) = 4294967295#32 <;>
  by_cases h31 : fld w 31 31 = 1 <;>
    simp [Ppc.arith, ldg, stg, advance, rA, rD, rB, Ppc.State.next, lsl0, h31, rec0, hb, hm, hm1]

theorem arith_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (c : List Instr) (h : tr31arith w (fld w 21 30) = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  by_cases h491 : fld w 21 30 = 491
  · exact divw_ok w s hop h491 c h
  unfold tr31arith at h
  split at h <;> rename_i hx <;> (try exact absurd hx h491) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx] <;>
    by_cases h31 : fld w 31 31 = 1 <;>
    simp [Ppc.arith, ldg, stg, advance, rA, rD, rB, Ppc.State.next, lsl0, h31, rec0, h491, setCa, carryToX6,
      Ppc.State.setCa, caIn, caIn_c, Ppc.State.ca]


theorem srawi_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 824) (c : List Instr)
    (h : tr31logical w (fld w 21 30) = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  simp only [tr31logical, hx, Option.some.injEq] at h; subst h
  simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
  have hm := and_mask_eq_zero ((toPpc s).gpr (Ppc.reg (fld w 6 10))) (fld w 16 20) (fld_16_20_lt w)
  by_cases h31 : fld w 31 31 = 1 <;>
  by_cases hz : (toPpc s).gpr (Ppc.reg (fld w 6 10)) &&& BitVec.ofNat 32 (2 ^ fld w 16 20 - 1) = 0#32 <;>
  cases hb : ((toPpc s).gpr (Ppc.reg (fld w 6 10))).msb <;>
  simp_all [Ppc.arith, Ppc.logical, ldg, stg, advance, rA, rD, rB, Ppc.State.next, lsl0, rec0, setCa,
    Ppc.State.setCa, BitVec.msb_eq_getLsbD_last]

theorem and63 (r : W) : (r &&& 63#32).toNat = r.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem asr31 (x : W) : x.sshiftRight 31 = if x.msb then 4294967295#32 else 0#32 := by
  have hm := BitVec.msb_eq_getLsbD_last x
  cases h : x.msb <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [h] at hm <;>
  apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp [BitVec.getLsbD_sshiftRight, h, ← hm]

theorem c63 (r : W) : (addWithCarry (r &&& 63#32) 4294967263#32 true).2.2.2.1 = decide (32 ≤ r.toNat % 64) := by
  have := sub_c (r &&& 63#32) 32#32
  rw [show ~~~(32#32) = 4294967263#32 by decide] at this
  rw [this, BitVec.ult, and63]; by_cases h : r.toNat % 64 < 32 <;> simp [h] <;> omega

theorem and_ones (x : W) : x &&& 4294967295#32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4294967295#32).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.isLt

theorem n63 (r : W) : (r.toNat &&& 63) = r.toNat % 64 := Nat.and_two_pow_sub_one_eq_mod _ 6

theorem mask_n (n : Nat) (hn : n < 32) : (1#32 <<< n) - 1#32 = BitVec.ofNat 32 (2 ^ n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hn
  have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_sub, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1]
  omega

theorem msb_ne0 (x : W) (h : x.msb = true) : ¬ x = 0#32 := by
  intro e; subst e; simp at h

theorem sraw_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 792) (c : List Instr)
    (h : tr31logical w (fld w 21 30) = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  simp only [tr31logical, hx, Option.some.injEq] at h; subst h
  simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
  simp only [Ppc.arith, Ppc.logical]
  by_cases h31 : fld w 31 31 = 1 <;>
  simp [ldg, stg, advance, rA, rD, rB, Ppc.State.next, lsl0, rec0, setCa, Ppc.State.setCa, h31]
  all_goals
    generalize (toPpc s).gpr (Ppc.reg (fld w 16 20)) = rb
    generalize (toPpc s).gpr (Ppc.reg (fld w 6 10)) = x
    simp only [c63, n63]
    by_cases hn : 32 ≤ rb.toNat % 64
    · by_cases hz : x = 0#32
      · subst hz; simp [hn, asr31]
      · cases hb : x.msb <;> simp_all [asr31, and_ones, BitVec.msb_eq_getLsbD_last]
    · have hn' : rb.toNat % 64 < 32 := by omega
      have hm := and_mask_eq_zero x (rb.toNat % 64) hn'
      simp only [n63, hn, if_false, decide_false, Bool.false_eq_true]
      simp only [and63, Nat.mod_eq_of_lt hn']
      by_cases hz : x.toNat % 2 ^ (rb.toNat % 64) = 0 <;> cases hb : x.msb <;>
        simp_all [mask_n _ hn', and63, BitVec.msb_eq_getLsbD_last]

theorem logical_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (c : List Instr)
    (h : tr31logical w (fld w 21 30) = some c) :
    toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  by_cases h824 : fld w 21 30 = 824
  · exact srawi_ok w s hop h824 c h
  by_cases h792 : fld w 21 30 = 792
  · exact sraw_ok w s hop h792 c h
  unfold tr31logical at h
  split at h <;> rename_i hx <;> (try exact absurd hx h824) <;> (try exact absurd hx h792) <;>
    (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx] <;>
    by_cases h31 : fld w 31 31 = 1 <;>
    simp_all [Ppc.arith, Ppc.logical, ldg, stg, advance, rA, rD, rB, Ppc.State.next, lsl0, h31, rec0, notR, Ppc.clz32,
      setCa, Ppc.State.setCa, extsh_eq, extsb_eq]

theorem mfspr_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 339) (c : List Instr)
    (ha : tr31arith w (fld w 21 30) = none) (hl : tr31logical w (fld w 21 30) = none)
    (h : tr31 w = some c) : toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  simp only [tr31, ha, hl, hx] at h
  simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
  simp only [Ppc.arith, Ppc.logical, hx]
  have hk : fld w 16 20 * 32 + fld w 11 15 < 1024 := by
    have := fld_lt w 16 20; have := fld_lt w 11 15; simp at *; omega
  generalize fld w 16 20 * 32 + fld w 11 15 = k at h hk ⊢
  rw [hx] at ha hl
  simp only [ha, hl] at h
  simp only [if_true]
  by_cases he : k = 22 ∨ k = 268 ∨ k = 269
  · rw [if_pos he] at h; simp only [Option.some.injEq] at h; subst h
    rcases he with rfl|rfl|rfl <;> simp [needEnv, Ppc.State.external]
  · rw [if_neg he] at h; simp only [Option.some.injEq] at h; subst h
    by_cases h1 : k = 1
    · subst h1; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    by_cases h8 : k = 8
    · subst h8; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    by_cases h9 : k = 9
    · subst h9; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    have hc := ctx_sprSlot s k hk h1 h8 h9
    split <;> (try omega)
    simp [ldg, stg, advance, rD, Ppc.State.next, hc]
theorem mtspr_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (hx : fld w 21 30 = 467) (c : List Instr)
    (ha : tr31arith w (fld w 21 30) = none) (hl : tr31logical w (fld w 21 30) = none)
    (h : tr31 w = some c) : toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  simp only [tr31, ha, hl, hx] at h
  simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
  simp only [Ppc.arith, Ppc.logical, hx]
  have hk : fld w 16 20 * 32 + fld w 11 15 < 1024 := by
    have := fld_lt w 16 20; have := fld_lt w 11 15; simp at *; omega
  generalize fld w 16 20 * 32 + fld w 11 15 = k at h hk ⊢
  rw [hx] at ha hl
  simp only [ha, hl] at h
  simp only [show ¬ (467 = 339) by decide, if_false]
  by_cases he : k = 22 ∨ k = 284 ∨ k = 285 ∨ k = 923
  · rw [if_pos he] at h; simp only [Option.some.injEq] at h; subst h
    rcases he with rfl|rfl|rfl|rfl <;> simp [needEnv, Ppc.State.external]
  · rw [if_neg he] at h; simp only [Option.some.injEq] at h; subst h
    by_cases h1 : k = 1
    · subst h1; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    by_cases h8 : k = 8
    · subst h8; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    by_cases h9 : k = 9
    · subst h9; simp [sprSlot, ldg, stg, advance, rD, Ppc.State.next]
    have hc := toPpc_setCtx_spr s k hk h1 h8 h9
    split <;> (try omega)
    simp [ldg, stg, advance, rD, Ppc.State.next, hc]

theorem rest_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (c : List Instr)
    (ha : tr31arith w (fld w 21 30) = none) (hl : tr31logical w (fld w 21 30) = none)
    (h : tr31 w = some c) : toPpc (execAll c s) = Ppc.execCore w (toPpc s) := by
  by_cases h339 : fld w 21 30 = 339
  · exact mfspr_ok w s hop h339 c ha hl h
  by_cases h467 : fld w 21 30 = 467
  · exact mtspr_ok w s hop h467 c ha hl h
  have hsr : fld w 12 15 < 16 := by simpa using fld_lt w 12 15
  simp only [tr31, ha, hl] at h
  split at h <;> rename_i hx
  all_goals first
    | (simp at h; done)
    | exact absurd hx h339
    | exact absurd hx h467
    | (split at h
       · simp at h
       · rename_i h10
         simp only [Option.some.injEq] at h; subst h
         simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx, h10, if_false]
         simp [Ppc.arith, Ppc.logical, ldg, stg, advance, rA, rD, rB, Ppc.State.next]
       done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
       simp [Ppc.arith, Ppc.logical, ldg, stg, advance, rA, rD, rB, Ppc.State.next, needEnv, Ppc.State.external,
         ctx_srSlot, toPpc_setCtx_sr _ _ hsr, crfMask, lsl0]
       done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
       simp [Ppc.arith, Ppc.logical, advance, Ppc.State.next, Ppc.setCrField, lsl0]
       done)

theorem tr31_ok (w : W) (s : State) (hop : fld w 0 5 = 31) (body : List Instr) (h : tr31 w = some body) :
    toPpc (execAll body s) = Ppc.execCore w (toPpc s) := by
  cases ha : tr31arith w (fld w 21 30) with
  | some c =>
    simp only [tr31, ha, Option.some.injEq] at h; subst h; exact arith_ok w s hop _ ha
  | none =>
    cases hl : tr31logical w (fld w 21 30) with
    | some c =>
      simp only [tr31, ha, hl, Option.some.injEq] at h; subst h; exact logical_ok w s hop _ hl
    | none => exact rest_ok w s hop body ha hl h

/-! ## Opcode 19 -/

@[simp] theorem ctx_srr0 (s : State) : s.ctx (sprK 26) = (toPpc s).spr 26 := by cases s; rfl
@[simp] theorem ctx_srr1 (s : State) : s.ctx (sprK 27) = (toPpc s).spr 27 := by cases s; rfl

theorem tr19_ok (w : W) (s : State) (hop : fld w 0 5 = 19) (body : List Instr) (h : tr19 w = some body) :
    toPpc (execAll body s) = Ppc.execCore w (toPpc s) := by
  simp only [tr19] at h
  split at h <;> rename_i hxo
  · simp only [Option.some.injEq] at h; subst h
    simp only [Ppc.execCore, hop, hxo]
    by_cases h31 : fld w 31 31 = 1 <;> simp [ldg, stg, advance, lsl0, h31, Ppc.State.next] <;> split <;> rfl
  · split at h; · simp at h
    rename_i h4
    simp only [Option.some.injEq] at h; subst h
    simp only [Ppc.execCore, hop, hxo]
    by_cases h31 : fld w 31 31 = 1 <;> simp [ldg, stg, advance, lsl0, h31, h4, Ppc.State.next] <;> split <;> rfl
  · simp only [Option.some.injEq] at h; subst h
    simp only [Ppc.execCore, hop, hxo]
    simp [advance, Ppc.State.next]
  · simp only [Option.some.injEq] at h; subst h
    simp only [Ppc.execCore, hop, hxo]
    simp [rfiCode, lsl0]
  · rename_i op
    cases hop' : crOp (fld w 21 30) with
    | none => simp [hop'] at h
    | some c =>
      simp only [hop', bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      unfold crOp at hop'
      split at hop' <;> rename_i hx <;> simp only [Option.some.injEq, reduceCtorEq] at hop' <;> subst hop' <;>
        simp only [Ppc.execCore, hop, hx] <;>
        simp [ldg, stg, advance, lsl0, Ppc.State.next, Ppc.setCrBit, Ppc.crBit]

/-! ## Every instruction -/

private theorem toPpc_adv (s : State) : toPpc (execAll advance s) = (toPpc s).next := by
  simp [advance, Ppc.State.next]

private theorem toPpc_cmpImm (f : Nat) (sg : Bool) (a : Reg) (v : W) (hv : v.toNat < 4096) (s : State) :
    toPpc (execAll (.subsImm .zr a (v.extractLsb' 0 12) false :: crTail f sg) s) =
      { toPpc s with cr := cmpCr (toPpc s) f sg (s.r (.reg a)) v } := by
  have heq : (v.extractLsb' 0 12).setWidth 32 <<< 0 = v := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hv]; omega
  rw [← toPpc_setCtx_cr]
  apply toPpc_ext
  · simp only [execAll_cons, exec_subsImm, Option.getD_some, Bool.false_eq_true, if_false, heq, w_zr]
    rw [crTail_ctx]
    simp only [toPpc_flags, flags_z, cmpCr]
    cases sg <;> simp only [Cond.holds, flags_n, flags_z, flags_c, flags_v, Bool.false_eq_true, if_false, if_true]
    · rw [sub_gt_u, sub_c, sub_z, Bool.not_not]; rfl
    · rw [sub_gt_s, sub_n_ne_v, sub_z]; rfl
  · simp only [execAll_cons, exec_subsImm, Option.getD_some, w_zr]
    rw [crTail_mem]; rfl

set_option maxHeartbeats 400000 in
theorem plainOp_ok (w : W) (s : State) (body : List Instr) (h : plainOp w = some body) :
    toPpc (execAll body s) = Ppc.execCore w (toPpc s) := by
  unfold plainOp at h
  split at h <;> rename_i hop
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [Ppc.execCore, hop]
       by_cases h0 : fld w 11 15 = 0 <;> by_cases h30 : fld w 30 30 = 1 <;> by_cases h31 : fld w 31 31 = 1 <;>
       simp [ldg, stg, advance, rA, rD, rB, Ppc.State.next, ldA0, lsl0, carryToX6, setCa, Ppc.State.setCa, rec0,
         h0, h30, h31] <;>
       (try (split <;> simp [*])) <;> (try (split <;> rfl))
       done)
    | (split at h
       · simp at h
       · rename_i h10
         simp only [Option.some.injEq] at h; subst h
         simp only [Ppc.execCore, hop, h10, if_false]
         split
         · rename_i hv
           simp only [execAll_append, toPpc_adv]
           rw [toPpc_cmpImm _ _ _ _ hv]
           simp [ldg, rA, Ppc.State.next]
         · simp [ldg, advance, rA, Ppc.State.next]
       done)
    | exact tr19_ok w s hop body h
    | exact tr31_ok w s hop body h
    | exact fp63_ok w s hop body h
    | exact paired_ok w s hop body h
    | exact arith59_ok w s hop body (by simpa [Impl.fp59] using h)
    | (simp only [Option.some.injEq] at h; subst h
       simp only [Ppc.execCore, hop]
       simp [needEnv, Ppc.State.external, faultCode, Ppc.State.fault]
       done)

end Proof
