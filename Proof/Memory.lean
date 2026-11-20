import Proof.FloatMemory

/-! `lmw`, `stmw`, `dcbz`, and the opcode 31 memory accesses meet `TrOk`. -/
namespace Proof
open Spec Arm Impl Lemmas
set_option linter.unusedSimpArgs false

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
    simp only [Ppc.execCore, hop]; by_cases h0 : fld w 11 15 = 0 <;> simp_all [rA]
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
    simp only [Ppc.execCore, hop]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [advance, rA, rD, Ppc.State.next]

theorem lmw_ok (w : W) (hop : fld w 0 5 = 46) :
    TrOk w (memTr (eaD w false) (multiple lmwStep w ++ advance)) := by
  apply memTr_ok w _ _ (eaD_view w)
  · intro s hr; rw [eaD_x1] at hr
    simp only [Ppc.execCore, hop]; by_cases h0 : fld w 11 15 = 0 <;> simp_all [rA]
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
    simp only [Ppc.execCore, hop]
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
    simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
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
    simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]
    by_cases h0 : fld w 11 15 = 0 <;> simp_all [advance, rA, rB, rD, Ppc.State.next, Ppc.arith, Ppc.logical]


/-- X-form loads. -/
theorem memOp31L_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t)
    (hc : fld w 21 30 ∉ [151, 183, 215, 247, 407, 439, 918, 662] ++ [535, 567, 599, 631, 663, 695, 727, 759, 983, 1014]) : TrOk w t := by
  simp only [memOp, hop] at h
  split at h <;> rename_i hx <;> (try simp at h) <;> (try (simp [hx] at hc; done)) <;>
  simp only [loadOp, storeOp, loadVal, storeVal, bind, Option.bind, pure, Option.some.injEq] at h <;> subst h <;>
  apply memTr_ok <;> intro s <;>
  (try intro hr) <;> (try simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]) <;>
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
  (try intro hr) <;> (try simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx]) <;>
  by_cases h0 : fld w 11 15 = 0 <;>
  simp_all [Ppc.arith, Ppc.logical, eaX, ldA0, ldg, stg, rA, rB, rD, ramCheck, lsl0, advance, Ppc.State.next,
    Ppc.State.external, lhz_eq', lha_eq', lhbrx_eq, lwbrx_eq, sth_bytes, sthbrx_eq, stwbrx_eq, bswap32_bswap32]

/-- X-form floating-point loads and stores. -/
theorem memOp31F_ok (w : W) (hop : fld w 0 5 = 31) (t : Tr) (h : memOp w = some t)
    (hc : fld w 21 30 ∈ [535, 567, 599, 631, 663, 695, 727, 759, 983]) : TrOk w t := by
  simp only [memOp, hop] at h
  split at h <;> rename_i hx <;> (try simp at h) <;> (try (simp [hx] at hc; done)) <;>
  apply fpMemX_ok w _ _ t h <;> intro s <;> simp only [Ppc.execCore, hop, fld_22_30, fld_21_21, hx] <;>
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
