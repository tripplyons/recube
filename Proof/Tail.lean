import Proof.Block.Run

/-! Correctness of general and specialized block endings. -/
namespace Proof
open Spec Arm Impl

/-- Every guard jumps to a block whose entry is the guard's address. -/
def GoodTargets (p : Program) (g : List (W × Nat)) : Prop :=
  ∀ t j, (t, j) ∈ g → ∃ b, p.blocks[j]? = some b ∧ b.entry = t

/-- Where a block ending leaves the block: either exiting with guest state `tgt`, or
jumping to block `j'` in strictly fewer steps with `(toPpc (setCtx s' slotPC b'.entry)) = tgt`. -/
def EndResult (p : Program) (n : Nat) (tgt : Ppc.State) (t : State) : Prop :=
  toPpc t = tgt ∨
  ∃ m < n, ∃ j' b' s', p.blocks[j']? = some b' ∧ (toPpc s').status = 0 ∧
    toPpc (setCtx s' slotPC b'.entry) = tgt ∧ RunN p m j' 0 s' t

theorem setCtx_self (s : State) (k : Fin 2048) : setCtx s k (s.ctx k) = s := by
  cases s; simp only [setCtx]; congr; funext i; split <;> simp_all

theorem guards_ok (p : Program) (j : Nat) (g : List (W × Nat)) (hg : GoodTargets p g) :
    ∀ base n s t, (∀ d, p.fetch j (base + d) = (guards base g)[d]?) → RunN p n j base s t →
      s.r (.reg x0) = (toPpc s).pc → (toPpc s).status = 0 → EndResult p n (toPpc s) t := by
  induction g with
  | nil =>
    intro base n s t hf h _ _
    left; rw [runN_exit (by simpa [guards] using hf 0) h]
  | cons e g ih =>
    obtain ⟨T, jT⟩ := e
    intro base n s t hf h hx hst
    let m := movi x1 T
    have hml : ∀ d < m.length, p.fetch j (base + d) = m[d]? := fun d hd => by
      rw [hf d]; simp [guards, m, List.getElem?_append_left hd]
    obtain ⟨n1, hn1, h1⟩ := runN_list p j m base n s t hml (movi_data x1 T) h
    rw [execAll_movi] at h1
    have fe : p.fetch j (base + m.length) = some (.log .eor (.reg x2) (.reg x0) (.reg x1) .lsl 0) := by
      rw [hf m.length]; simp [guards, m]
    have fc : p.fetch j (base + m.length + 1) = some (.cbz true x2 (base + (m.length + 3))) := by
      rw [show base + m.length + 1 = base + (m.length + 1) by omega, hf]
      simp [guards, m]
    have fj : p.fetch j (base + m.length + 2) = some (.jmp jT) := by
      rw [show base + m.length + 2 = base + (m.length + 2) by omega, hf]
      simp [guards, m]
    obtain ⟨n2, e2, h2⟩ := runN_data fe (by rfl) h1
    obtain ⟨n3, blk', i', s', e3, hn, h3⟩ := runN_inv fc (by simp) h2
    simp [next] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    split at h3
    · rename_i heq
      obtain ⟨n4, blk', i', s', e4, hn, h4⟩ := runN_inv fj (by simp) (by simpa [Nat.add_assoc] using h3)
      simp [next] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨b, hb, he⟩ := hg T jT (by simp)
      right
      refine ⟨n4, by omega, jT, b, _, hb, by simp [hst], ?_, h4⟩
      have hpc : s.ctx slotPC = b.entry := by rw [he, ← heq, hx]; rfl
      simp [← hpc]
    · have hf' : ∀ d, p.fetch j (base + (m.length + 3) + d) = (guards (base + (m.length + 3)) g)[d]? := by
        intro d; rw [Nat.add_assoc, hf (m.length + 3 + d)]
        simp only [guards, m, List.append_assoc, List.cons_append, Nat.add_assoc]
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [Nat.add_comm 3 d]
      rcases ih (fun t j h => hg t j (by simp [h])) (base + (m.length + 3)) n3 _ t hf' h3
        (by simp [x0, x1, x2, hx]) (by simpa using hst) with h | ⟨m', hm', rest⟩
      · left; simpa using h
      · right; simp only [toPpc_w] at rest; exact ⟨m', by omega, rest⟩

theorem tail_ok (p : Program) (j L : Nat) (g : List (W × Nat)) (hg : GoodTargets p g) (n : Nat)
    (s t : State) (hf : ∀ d, p.fetch j (L + d) = (tail L g)[d]?) (h : RunN p n j L s t) :
    EndResult p n (toPpc s) t := by
  have f0 := hf 0; have f1 := hf 1; have f2 := hf 2; have f3 := hf 3
  simp [tail] at f0 f1 f2 f3
  obtain ⟨n1, e1, h1⟩ := runN_data f0 (by rfl) h
  obtain ⟨n2, blk', i', s', e2, hn, h2⟩ := runN_inv f1 (by simp) h1
  simp [next] at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  split at h2
  · rename_i hz
    obtain ⟨n3, e3, h3⟩ := runN_data f3 (by rfl) h2
    have hf' : ∀ d, p.fetch j (L + 3 + 1 + d) = (guards (L + 4) g)[d]? := by
      intro d; rw [show L + 3 + 1 + d = L + (4 + d) by omega, hf (4 + d), Nat.add_comm 4 d]; simp [tail]
    rcases guards_ok p j g hg (L + 3 + 1) n3 _ t hf' h3 (by simp) (by simp; exact hz)
      with h | ⟨m, hm, rest⟩
    · left; simpa using h
    · right; simp only [exec_ldrC, Option.getD_some, toPpc_w] at rest; exact ⟨m, by omega, rest⟩
  · left; rw [runN_exit f2 h2]; simp

theorem setLrCode_data (lrVal : Option W) : (setLrCode lrVal).all isData = true := by
  cases lrVal <;> simp [setLrCode, isData]

theorem execAll_setLrCode (lrVal : Option W) (s : State) :
    toPpc (execAll (setLrCode lrVal) s) =
      match lrVal with | none => toPpc s | some v => { toPpc s with lr := v } := by
  cases lrVal <;> simp [setLrCode]

/-- Step past `[.ldrC x0 slotStatus, .cbz true x0 stopOff]` when `(toPpc s).status = 0`. -/
theorem step_status0 {p : Program} {j L stopOff n : Nat} {s t : State}
    (f0 : p.fetch j L = some (.ldrC x0 slotStatus))
    (f1 : p.fetch j (L + 1) = some (.cbz true x0 stopOff))
    (hst : (toPpc s).status = 0) (h : RunN p n j L s t) :
    ∃ m, n = m + 2 ∧ RunN p m j (L + 2) (s.w (.reg x0) 0) t := by
  obtain ⟨n1, rfl, h1⟩ := runN_data f0 (by rfl) h
  obtain ⟨n2, blk', i', s', rfl, hn, h2⟩ := runN_inv f1 (by simp) h1
  have hs0 : s.ctx slotStatus = 0 := hst
  simp only [exec_ldrC, Option.getD_some, hs0, next, r_w_same, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, beq_iff_eq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  exact ⟨n2, by omega, h2⟩

theorem step_jmp {p : Program} {j o jT n : Nat} {s t : State}
    (fj : p.fetch j o = some (.jmp jT)) (h : RunN p n j o s t) :
    ∃ m, n = m + 1 ∧ RunN p m jT 0 s t := by
  obtain ⟨m, blk', i', s', rfl, hn, h1⟩ := runN_inv fj (by simp) h
  simp only [next, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  exact ⟨m, rfl, h1⟩

theorem directJump_ok (p : Program) (j L jF n : Nat) (nextPC : W) (bF : Block) (s t : State)
    (hbF : p.blocks[jF]? = some bF) (heF : bF.entry = nextPC) (hst : (toPpc s).status = 0)
    (hf : ∀ d, p.fetch j (L + d) = (compileEnding L (.directJump nextPC jF))[d]?)
    (h : RunN p n j L s t) :
    EndResult p n (toPpc (setCtx s slotPC nextPC)) t := by
  obtain ⟨m, rfl, h2⟩ := step_status0 (by simpa [compileEnding] using hf 0) (by simpa [compileEnding] using hf 1) hst h
  obtain ⟨m', rfl, h3⟩ := step_jmp (by simpa [compileEnding] using hf 2) h2
  right; refine ⟨m', by omega, jF, bF, _, hbF, by simp [hst], by simp [heF], h3⟩

private theorem getElem?_cons2 {α} (a b : α) (r : List α) (d : Nat) : (a :: b :: r)[2 + d]? = r[d]? := by
  rw [Nat.add_comm]; rfl

theorem branchUncond_ok (p : Program) (j L jT n : Nat) (lastPC target : W) (lrVal : Option W) (bT : Block) (s t : State)
    (hbT : p.blocks[jT]? = some bT) (heT : bT.entry = target) (hst : (toPpc s).status = 0)
    (hf : ∀ d, p.fetch j (L + d) = (compileEnding L (.branchUncond lastPC lrVal jT))[d]?)
    (h : RunN p n j L s t) :
    EndResult p n { (match lrVal with | none => toPpc s | some v => { toPpc s with lr := v }) with pc := target } t := by
  let lr := setLrCode lrVal
  obtain ⟨m1, rfl, h1⟩ := step_status0 (by simpa [compileEnding] using hf 0) (by simpa [compileEnding] using hf 1) hst h
  obtain ⟨m2, hm2, h2⟩ := runN_list p j lr (L + 2) m1 _ t (fun d hd => by
    rw [show L + 2 + d = L + (2 + d) by omega, hf (2 + d)]
    simp only [compileEnding, lr, List.cons_append, List.nil_append, getElem?_cons2, List.append_assoc]
    rw [List.getElem?_append_left hd]) (setLrCode_data lrVal) h1
  have fj : p.fetch j (L + 2 + lr.length) = some (.jmp jT) := by
    rw [show L + 2 + lr.length = L + (2 + lr.length) by omega, hf (2 + lr.length)]
    simp [compileEnding, lr, getElem?_cons2]
  obtain ⟨m3, rfl, h3⟩ := step_jmp fj h2
  right
  refine ⟨m3, by omega, jT, bT, _, hbT, ?_, ?_, h3⟩
  · cases lrVal <;> simp [lr, setLrCode, hst]
  · cases lrVal <;> simp [lr, setLrCode, heT]

theorem branchCr_ok (p : Program) (j L jT jF n : Nat) (lastPC target : W) (lrVal : Option W)
    (bit : Fin 32) (inv : Bool) (bT bF : Block) (s t : State)
    (hbT : p.blocks[jT]? = some bT) (heT : bT.entry = target)
    (hbF : p.blocks[jF]? = some bF) (heF : bF.entry = lastPC + 4) (hst : (toPpc s).status = 0)
    (hf : ∀ d, p.fetch j (L + d) = (compileEnding L (.branchCr lastPC lrVal bit inv jT jF))[d]?)
    (h : RunN p n j L s t) :
    let s1 := match lrVal with | none => toPpc s | some v => { toPpc s with lr := v }
    let taken := ((toPpc s).cr.getLsbD bit.val) != inv
    EndResult p n { s1 with pc := if taken then target else lastPC + 4 } t := by
  let lr := setLrCode lrVal
  obtain ⟨m1, rfl, h1⟩ := step_status0 (by simpa [compileEnding] using hf 0) (by simpa [compileEnding] using hf 1) hst h
  obtain ⟨m2, hm2, h2⟩ := runN_list p j lr (L + 2) m1 _ t (fun d hd => by
    rw [show L + 2 + d = L + (2 + d) by omega, hf (2 + d)]
    simp only [compileEnding, lr, List.cons_append, List.nil_append, getElem?_cons2, List.append_assoc]
    rw [List.getElem?_append_left hd]) (setLrCode_data lrVal) h1
  have fcr : p.fetch j (L + 2 + lr.length) = some (.ldrC x9 slotCR) := by
    rw [show L + 2 + lr.length = L + (2 + lr.length) by omega, hf (2 + lr.length)]
    simp [compileEnding, lr, getElem?_cons2]
  have ftb : p.fetch j (L + 2 + lr.length + 1) = some (.tbz inv x9 bit (L + 5 + lr.length)) := by
    rw [show L + 2 + lr.length + 1 = L + (2 + (lr.length + 1)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  have fjt : p.fetch j (L + 2 + lr.length + 2) = some (.jmp jT) := by
    rw [show L + 2 + lr.length + 2 = L + (2 + (lr.length + 2)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  have fjf : p.fetch j (L + 5 + lr.length) = some (.jmp jF) := by
    rw [show L + 5 + lr.length = L + (2 + (lr.length + 3)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  obtain ⟨m3, rfl, h3⟩ := runN_data fcr (by rfl) h2
  obtain ⟨m4, blk', i', s', rfl, hn, h4⟩ := runN_inv ftb (by simp) h3
  simp only [next, exec_ldrC, Option.getD_some, r_w_same, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  have hcr : (execAll lr (s.w (.reg x0) 0)).ctx slotCR = (toPpc s).cr := by
    cases lrVal <;> simp [lr, setLrCode]
  rw [hcr] at h4
  by_cases hcond : ((toPpc s).cr.getLsbD bit.val == inv) = true
  · simp only [hcond, ↓reduceIte] at h4
    obtain ⟨m5, rfl, h5⟩ := step_jmp fjf h4
    have hnt : (((toPpc s).cr.getLsbD bit.val) != inv) = false := by
      cases hbit : (toPpc s).cr.getLsbD bit.val <;> cases inv <;> simp_all
    dsimp only; rw [hnt]
    right; refine ⟨m5, by omega, jF, bF, _, hbF, ?_, ?_, h5⟩
    · cases lrVal <;> simp [lr, setLrCode, hst]
    · cases lrVal <;> simp [lr, setLrCode, heF]
  · simp only [hcond] at h4
    obtain ⟨m5, rfl, h5⟩ := step_jmp fjt (by simpa [Nat.add_assoc] using h4)
    have ht : (((toPpc s).cr.getLsbD bit.val) != inv) = true := by
      cases hbit : (toPpc s).cr.getLsbD bit.val <;> cases inv <;> simp_all
    dsimp only; rw [ht]
    right; refine ⟨m5, by omega, jT, bT, _, hbT, ?_, ?_, h5⟩
    · cases lrVal <;> simp [lr, setLrCode, hst]
    · cases lrVal <;> simp [lr, setLrCode, heT]

theorem branchCtr_ok (p : Program) (j L jT jF n : Nat) (lastPC target : W) (lrVal : Option W)
    (nzFall : Bool) (bT bF : Block) (s t : State)
    (hbT : p.blocks[jT]? = some bT) (heT : bT.entry = target)
    (hbF : p.blocks[jF]? = some bF) (heF : bF.entry = lastPC + 4) (hst : (toPpc s).status = 0)
    (hf : ∀ d, p.fetch j (L + d) = (compileEnding L (.branchCtr lastPC lrVal nzFall jT jF))[d]?)
    (h : RunN p n j L s t) :
    let s1 := { (match lrVal with | none => toPpc s | some v => { toPpc s with lr := v }) with ctr := (toPpc s).ctr - 1 }
    let taken := (decide ((toPpc s).ctr - 1 ≠ 0)) != nzFall
    EndResult p n { s1 with pc := if taken then target else lastPC + 4 } t := by
  let lr := setLrCode lrVal
  obtain ⟨m1, rfl, h1⟩ := step_status0 (by simpa [compileEnding] using hf 0) (by simpa [compileEnding] using hf 1) hst h
  obtain ⟨m2, hm2, h2⟩ := runN_list p j lr (L + 2) m1 _ t (fun d hd => by
    rw [show L + 2 + d = L + (2 + d) by omega, hf (2 + d)]
    simp only [compileEnding, lr, List.cons_append, List.nil_append, getElem?_cons2, List.append_assoc]
    rw [List.getElem?_append_left hd]) (setLrCode_data lrVal) h1
  let ctrOps : List Instr := [.ldrC x5 slotCTR, .subImm x5 x5 1 false, .strC (.reg x5) slotCTR]
  obtain ⟨m3, hm3, h3⟩ := runN_list p j ctrOps (L + 2 + lr.length) m2 _ t (fun d hd => by
    rw [show L + 2 + lr.length + d = L + (2 + (lr.length + d)) by omega, hf]
    have : d = 0 ∨ d = 1 ∨ d = 2 := by simp [ctrOps] at hd; omega
    rcases this with rfl | rfl | rfl <;> simp [compileEnding, lr, ctrOps, getElem?_cons2]) (by decide) h2
  have fcb : p.fetch j (L + 2 + lr.length + 3) = some (.cbz nzFall x5 (L + 7 + lr.length)) := by
    rw [show L + 2 + lr.length + 3 = L + (2 + (lr.length + 3)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  have fjt : p.fetch j (L + 2 + lr.length + 4) = some (.jmp jT) := by
    rw [show L + 2 + lr.length + 4 = L + (2 + (lr.length + 4)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  have fjf : p.fetch j (L + 7 + lr.length) = some (.jmp jF) := by
    rw [show L + 7 + lr.length = L + (2 + (lr.length + 5)) by omega, hf]
    simp [compileEnding, lr, getElem?_cons2]
  obtain ⟨m4, blk', i', s', rfl, hn, h4⟩ := runN_inv fcb (by simp) (by simpa [ctrOps] using h3)
  simp only [next, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, rfl, rfl⟩ := hn
  have hctr_lr : (toPpc (execAll lr (s.w (.reg x0) 0#32))).ctr = (toPpc s).ctr := by
    cases lrVal <;> simp [lr, setLrCode]
  simp only [r_w_same, hctr_lr] at h4
  by_cases hcond : (decide ((toPpc s).ctr - 1#32 ≠ 0) == nzFall) = true
  · simp only [hcond, ↓reduceIte] at h4
    obtain ⟨m5, rfl, h5⟩ := step_jmp fjf h4
    have hnt : (decide ((toPpc s).ctr - 1#32 ≠ 0) != nzFall) = false := by
      cases hd : decide ((toPpc s).ctr - 1#32 ≠ 0) <;> cases nzFall <;> simp_all
    dsimp only; rw [show (decide ((toPpc s).ctr - 1 ≠ 0) != nzFall) = false from hnt]
    right; refine ⟨m5, by omega, jF, bF, _, hbF, ?_, ?_, h5⟩
    · cases lrVal <;> simp [lr, setLrCode, hst]
    · cases lrVal <;> simp [lr, setLrCode, heF]
  · simp only [hcond] at h4
    obtain ⟨m5, rfl, h5⟩ := step_jmp fjt (by simpa [Nat.add_assoc] using h4)
    have ht : (decide ((toPpc s).ctr - 1#32 ≠ 0) != nzFall) = true := by
      cases hd : decide ((toPpc s).ctr - 1#32 ≠ 0) <;> cases nzFall <;> simp_all
    dsimp only; rw [show (decide ((toPpc s).ctr - 1 ≠ 0) != nzFall) = true from ht]
    right; refine ⟨m5, by omega, jT, bT, _, hbT, ?_, ?_, h5⟩
    · cases lrVal <;> simp [lr, setLrCode, hst]
    · cases lrVal <;> simp [lr, setLrCode, heT]

theorem indirectReg_ok (p : Program) (j L n : Nat) (slot : Fin 2048) (s t : State)
    (hf : ∀ d, p.fetch j (L + d) = (compileEnding L (.indirectReg slot))[d]?)
    (h : RunN p n j L s t) :
    EndResult p n { toPpc s with pc := s.ctx slot &&& ~~~3#32 } t := by
  let ops : List Instr := [.ldrC x6 slot, .movn x2 3 false, lsl0 .and x6 x6 x2, .strC (.reg x6) slotPC]
  obtain ⟨m, -, h1⟩ := runN_list p j ops L n s t (fun d hd => by
    rw [hf d]
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by simp [ops] at hd; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [compileEnding, ops]) (by simp [ops, isData, lsl0]) h
  have fe : p.fetch j (L + 4) = some .exit := by simpa [compileEnding] using hf 4
  have ht := runN_exit fe (by simpa [ops] using h1)
  left; rw [ht]; simp [lsl0]

end Proof
