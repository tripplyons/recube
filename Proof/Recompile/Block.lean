import Proof.Tail

/-! Block lookup, fallback code, and the guest semantics of direct branches. -/
namespace Proof
open Spec Arm Impl

theorem run_add (img : Image) (a b : Nat) (x : Ppc.State) :
    Ppc.run img (a + b) x = Ppc.run img b (Ppc.run img a x) := by
  induction a generalizing x with
  | zero => simp [Ppc.run]
  | succ a ih => rw [Nat.add_right_comm]; simp only [Ppc.run]; exact ih _

theorem lookupTarget_good (img : Image) (idx : Std.HashMap Nat Nat) (t : W) (j : Nat)
    (h : lookupTarget ((rawBlocks img).map RawBlock.entry).toArray idx t = some j) :
    ∃ b, (recompile img).blocks[j]? = some b ∧ b.entry = t := by
  simp only [lookupTarget] at h
  split at h
  · split at h
    · rename_i he
      simp only [Option.some.injEq] at h; subst h
      simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨z, hz, rfl⟩ := he
      exact ⟨_, by simp [recompile, hz]; rfl, rfl⟩
    · simp at h
  · simp at h

theorem jumps_good (img : Image) (idx : Std.HashMap Nat Nat) (last : W) :
    GoodTargets (recompile img) (jumps img ((rawBlocks img).map RawBlock.entry).toArray idx last) := by
  intro t jT hm
  simp only [jumps, List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨t', -, j', hj', heq⟩ := hm
  simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
  exact lookupTarget_good img idx t' j' hj'

theorem block_facts (img : Image) (j : Nat) (b : Block) (hb : (recompile img).blocks[j]? = some b) :
    ∃ stop len ts rb,
      gather img stop len rb.entry = some ts ∧
      splitItems rb.entry false ts = some (rb.pref, rb.lastPC, rb.lastWord, rb.lastTr, rb.lastFp) ∧
      (itemInstrs rb.pref).all isData = true ∧
      (itemInstrs (trItems rb.lastPC rb.lastTr true rb.lastFp)).all isData = true ∧
      (itemInstrs (trItems rb.lastPC rb.lastTr false rb.lastFp)).all isData = true ∧
      b = mkBlock img ((rawBlocks img).map RawBlock.entry).toArray
            (entryIndex ((rawBlocks img).map RawBlock.entry).toArray) rb := by
  have hb' := hb
  simp only [recompile, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hb'
  obtain ⟨rb, hrb, rfl⟩ := hb'
  have hmem := List.mem_of_getElem? hrb
  simp only [rawBlocks, List.mem_append, List.mem_filterMap] at hmem
  have hraw : ∃ stop len, rawAt img stop len rb.entry = some rb := by
    rcases hmem with ⟨pc, -, h⟩ | ⟨pc, -, h⟩ <;>
    · split at h
      · have he : rb.entry = pc := by
          simp only [rawAt] at h; split at h; · simp at h
          split at h; · simp at h
          split at h; · simp only [Option.some.injEq] at h; rw [← h]
          · simp at h
        rw [he]; exact ⟨_, _, h⟩
      · simp at h
  obtain ⟨stop, len, hy⟩ := hraw
  simp only [rawAt] at hy
  cases hg : gather img stop len rb.entry with
  | none => simp [hg] at hy
  | some ts =>
    simp only [hg] at hy
    cases hs : splitItems rb.entry false ts with
    | none => simp [hs] at hy
    | some q =>
      obtain ⟨pref, lpc, lw, lt, lfp⟩ := q
      simp only [hs] at hy
      split at hy
      · rename_i hd
        simp only [Option.some.injEq] at hy
        cases rb; simp only [RawBlock.mk.injEq] at hy
        obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hy
        simp only [Bool.and_eq_true] at hd
        exact ⟨stop, len, ts, _, hg, hs, hd.1.1, hd.1.2, hd.2, rfl⟩
      · simp at hy

theorem fallback_ok (img : Image) (j L n : Nat) (rb : RawBlock) (g : List (W × Nat)) (u t : State)
    (hw : img.fetch rb.lastPC = some rb.lastWord) (ht : translate rb.lastWord = some rb.lastTr)
    (hgood : GoodTargets (recompile img) g)
    (hd : (itemInstrs (trItems rb.lastPC rb.lastTr true rb.lastFp)).all isData = true)
    (hst : (toPpc u).status = 0) (hfp : rb.lastFp = true → (toPpc u).fpOn = true)
    (hcode : ∀ d, (recompile img).fetch j (L + d) =
      (compile L (trItems rb.lastPC rb.lastTr true rb.lastFp) ++
        tail (L + (compile L (trItems rb.lastPC rb.lastTr true rb.lastFp)).length) g)[d]?)
    (hrun : RunN (recompile img) n j L u t) :
    EndResult (recompile img) n (Ppc.run img 1 (toPpc (setCtx u slotPC rb.lastPC))) t := by
  obtain ⟨hok, hf⟩ := translate_ok rb.lastWord rb.lastTr ht
  let lastIt := trItems rb.lastPC rb.lastTr true rb.lastFp
  have hfc : ∀ d < (compile L lastIt).length, (recompile img).fetch j (L + d) = (compile L lastIt)[d]? := fun d hdl => by
    rw [hcode d, List.getElem?_append_left hdl]
  have hr := runN_items (recompile img) j lastIt L n u t hfc hd hrun
  have hl := last_ok img rb.lastPC rb.lastWord rb.lastTr rb.lastFp hok hf hw u hst hfp
  cases hx : execItems lastIt u with
  | inr v =>
    rw [hx] at hr hl; simp only [outSt, Sum.elim_inr, id] at hl; left; rw [hr, hl]
  | inl v =>
    rw [hx] at hr hl; simp only [outSt, Sum.elim_inl, id] at hl
    obtain ⟨m, hm, h'⟩ := hr
    have hft : ∀ d, (recompile img).fetch j (L + (compile L lastIt).length + d) =
        (tail (L + (compile L lastIt).length) g)[d]? := fun d => by
      rw [Nat.add_assoc, hcode ((compile L lastIt).length + d), List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [lastIt]
    rcases tail_ok (recompile img) j _ g hgood m v t hft h' with h1 | ⟨m', hm', rest⟩
    · left; rw [h1, hl]
    · right; rw [hl] at rest; exact ⟨m', by omega, rest⟩

theorem compile_append (o : Nat) (a b : List Item) :
    compile o (a ++ b) = compile o a ++ compile (o + (compile o a).length) b := by
  induction a generalizing o with
  | nil => simp [compile]
  | cons it r ih =>
    cases it with
    | op i => simp [compile, ih (o + 1), Nat.add_assoc, Nat.add_comm 1]
    | exitIf c st =>
      simp only [List.cons_append, compile, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
      rw [ih (o + st.length + 2)]
      rw [show o + st.length + 2 + (compile (o + st.length + 2) r).length =
        o + (st.length + (0 + (compile (o + st.length + 2) r).length + 1) + 1) by omega]

private theorem step_branch_core (img : Image) (u : State) (pc w : W)
    (hw : img.fetch pc = some w) (hst : (toPpc u).status = 0) (hfp : Ppc.usesFp w = false) :
    Ppc.run img 1 (toPpc (setCtx u slotPC pc)) = Ppc.execCore w (toPpc (setCtx u slotPC pc)) := by
  simp only [Ppc.run]
  rw [step_eq img _ w (by rw [toPpc_setCtx_pc]; exact hw) (by rw [toPpc_setCtx_pc]; exact hst)]
  rw [Ppc.exec, hfp]; rfl

theorem ppc_step_op18 (img : Image) (u : State) (pc w : W)
    (hw : img.fetch pc = some w) (hst : (toPpc u).status = 0) (hop : fld w 0 5 = 18) :
    let li : W := (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32
    let target := (if fld w 30 30 = 1 then 0 else pc) + li
    let lrVal := if fld w 31 31 = 1 then some (pc + 4) else none
    Ppc.run img 1 (toPpc (setCtx u slotPC pc)) =
      { (match lrVal with | none => toPpc u | some v => { toPpc u with lr := v }) with pc := target } := by
  have hfp : Ppc.usesFp w = false := by simp [Ppc.usesFp, hop]
  rw [step_branch_core img u pc w hw hst hfp, toPpc_setCtx_pc]
  simp only [Ppc.execCore, hop]
  by_cases h30 : fld w 30 30 = 1 <;> by_cases h31 : fld w 31 31 = 1 <;> simp [h30, h31]

theorem ppc_step_op16 (img : Image) (u : State) (pc w : W)
    (hw : img.fetch pc = some w) (hst : (toPpc u).status = 0) (hop : fld w 0 5 = 16) :
    let bo := fld w 6 10
    let bi := fld w 11 15
    let bd : W := (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32
    let target := (if fld w 30 30 = 1 then 0 else pc) + bd
    let r := Ppc.branchCond (toPpc u) bo bi
    let s1 := if fld w 31 31 = 1 then { r.1 with lr := pc + 4 } else r.1
    Ppc.run img 1 (toPpc (setCtx u slotPC pc)) = { s1 with pc := if r.2 then target else pc + 4 } := by
  have hfp : Ppc.usesFp w = false := by simp [Ppc.usesFp, hop]
  rw [step_branch_core img u pc w hw hst hfp, toPpc_setCtx_pc]
  simp only [Ppc.execCore, hop]
  by_cases h4 : fld w 6 10 &&& 4 = 0 <;> by_cases h16 : fld w 6 10 &&& 16 = 0 <;>
    by_cases h8 : fld w 6 10 &&& 8 = 0 <;> by_cases h2 : fld w 6 10 &&& 2 = 0 <;>
    by_cases h30 : fld w 30 30 = 1 <;> by_cases h31 : fld w 31 31 = 1 <;>
    simp [Ppc.branchCond, Ppc.crBit, Ppc.State.next, h4, h16, h8, h2, h30, h31] <;> split <;> rfl

theorem ppc_step_op19_ind (img : Image) (u : State) (pc w : W)
    (hw : img.fetch pc = some w) (hst : (toPpc u).status = 0) (hop : fld w 0 5 = 19)
    (hxo : fld w 21 30 = 16 ∨ fld w 21 30 = 528) (h4 : fld w 6 10 &&& 4 ≠ 0) (h16 : fld w 6 10 &&& 16 ≠ 0)
    (hlk : fld w 31 31 = 0) :
    Ppc.run img 1 (toPpc (setCtx u slotPC pc)) =
      { toPpc u with pc := u.ctx (if fld w 21 30 = 16 then slotLR else slotCTR) &&& ~~~3#32 } := by
  have hfp : Ppc.usesFp w = false := by simp [Ppc.usesFp, hop]
  rw [step_branch_core img u pc w hw hst hfp, toPpc_setCtx_pc]
  rcases hxo with hx | hx <;> simp [Ppc.execCore, hop, hx, Ppc.branchCond, h4, h16, hlk] <;> rfl

end Proof
