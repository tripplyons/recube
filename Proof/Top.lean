import Proof.Blocks

/-! Editable. Block chaining and the top-level correctness theorem. -/

namespace Proof
open Spec Arm Impl

/-- `Run` with a count of the steps taken. -/
inductive RunN (p : Program) : Nat → Nat → Nat → State → State → Prop where
  | exit : p.fetch blk i = some .exit → RunN p 0 blk i s s
  | step : p.fetch blk i = some ins → next ins blk i s = some (blk', i', s') →
      RunN p n blk' i' s' t → RunN p (n + 1) blk i s t

theorem run_runN {p : Program} {blk i : Nat} {s t : State} (h : Run p blk i s t) :
    ∃ n, RunN p n blk i s t := by
  induction h with
  | exit hf => exact ⟨0, .exit hf⟩
  | step hf hn _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .step hf hn h⟩

theorem runN_inv {p : Program} {n blk i : Nat} {s t : State} {ins : Instr}
    (hf : p.fetch blk i = some ins) (hne : ins ≠ .exit) (h : RunN p n blk i s t) :
    ∃ m blk' i' s', n = m + 1 ∧ next ins blk i s = some (blk', i', s') ∧ RunN p m blk' i' s' t := by
  cases h with
  | exit hf' => rw [hf] at hf'; cases hf'; exact absurd rfl hne
  | step hf' hn h' => rw [hf] at hf'; cases hf'; exact ⟨_, _, _, _, rfl, hn, h'⟩

theorem runN_data {p : Program} {n blk i : Nat} {s t : State} {ins : Instr}
    (hf : p.fetch blk i = some ins) (hd : isData ins = true) (h : RunN p n blk i s t) :
    ∃ m, n = m + 1 ∧ RunN p m blk (i + 1) ((exec ins s).getD s) t := by
  obtain ⟨m, blk', i', s', hn, hx, h'⟩ := runN_inv hf (by rintro rfl; simp [isData] at hd) h
  rw [next_data _ hd] at hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  exact ⟨m, hn, h'⟩

theorem runN_exit {p : Program} {n blk i : Nat} {s t : State}
    (hf : p.fetch blk i = some .exit) (h : RunN p n blk i s t) : t = s := by
  cases h with
  | exit _ => rfl
  | step hf' hn _ => rw [hf] at hf'; cases hf'; simp [next] at hn

/-- Straight-line code at offset `o` of block `j`. -/
theorem runN_list (p : Program) (j : Nat) : ∀ (l : List Instr) (o n : Nat) (s t : State),
    (∀ d < l.length, p.fetch j (o + d) = l[d]?) → l.all isData = true → RunN p n j o s t →
    ∃ m ≤ n, RunN p m j (o + l.length) (execAll l s) t := by
  intro l
  induction l with
  | nil => intro o n s t _ _ h; exact ⟨n, Nat.le_refl _, by simpa using h⟩
  | cons i r ih =>
    intro o n s t hf hd h
    simp only [List.all_cons, Bool.and_eq_true] at hd
    have f0 := hf 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at f0
    obtain ⟨m, rfl, h1⟩ := runN_data f0 hd.1 h
    obtain ⟨m', hm', h2⟩ := ih (o + 1) m _ t (fun d hd' => by
      rw [Nat.add_assoc, Nat.add_comm 1 d, hf (d + 1) (by simp; omega)]; simp) hd.2 h1
    refine ⟨m', by omega, ?_⟩
    rw [execAll_cons]; simpa [Nat.add_assoc, Nat.add_comm 1] using h2

/-- Compiled block items at offset `o` of block `j`. -/
theorem runN_items (p : Program) (j : Nat) : ∀ (items : List Item) (o n : Nat) (s t : State),
    (∀ d < (compile o items).length, p.fetch j (o + d) = (compile o items)[d]?) →
    (itemInstrs items).all isData = true → RunN p n j o s t →
    (match execItems items s with
     | .inl u => ∃ m ≤ n, RunN p m j (o + (compile o items).length) u t
     | .inr u => t = u) := by
  intro items
  induction items with
  | nil => intro o n s t _ _ h; exact ⟨n, Nat.le_refl _, by simpa [compile] using h⟩
  | cons it r ih =>
    intro o n s t hf hd h
    cases it with
    | op i =>
      simp only [itemInstrs, List.all_cons, Bool.and_eq_true] at hd
      have f0 := hf 0 (by simp [compile])
      simp only [compile, Nat.add_zero, List.getElem?_cons_zero] at f0
      obtain ⟨m, rfl, h1⟩ := runN_data f0 hd.1 h
      have := ih (o + 1) m _ t (fun d hd' => by
        rw [Nat.add_assoc, Nat.add_comm 1 d, hf (d + 1) (by simp [compile]; omega)]; simp [compile]) hd.2 h1
      simp only [execItems]
      split at this <;> rename_i heq <;> (try rw [heq])
      · obtain ⟨m', hm', h2⟩ := this
        exact ⟨m', by omega, by simpa [compile, Nat.add_assoc, Nat.add_comm 1] using h2⟩
      · exact this
    | exitIf c st =>
      simp only [itemInstrs, List.all_append, Bool.and_eq_true] at hd
      have hlen : (compile o (.exitIf c st :: r)).length = st.length + 2 + (compile (o + st.length + 2) r).length := by
        simp [compile]; omega
      have f0 := hf 0 (by rw [hlen]; omega)
      simp only [compile, Nat.add_zero, List.cons_append, List.getElem?_cons_zero] at f0
      obtain ⟨m, blk', i', s', rfl, hn, h1⟩ := runN_inv f0 (by simp) h
      simp only [next, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      simp only [execItems]
      rw [holds_not] at h1
      by_cases hc : c.holds s = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, if_false] at h1 ⊢
        obtain ⟨m', -, h2⟩ := runN_list p j st (o + 1) m s t (fun d hd' => by
          rw [Nat.add_assoc, Nat.add_comm 1 d, hf (d + 1) (by rw [hlen]; omega)]
          simp [compile, List.getElem?_append_left hd']) hd.1 h1
        have fe := hf (st.length + 1) (by rw [hlen]; omega)
        simp [compile] at fe
        exact runN_exit (by rw [show o + 1 + st.length = o + (st.length + 1) by omega, fe]) h2
      · simp only [hc, Bool.not_false, if_true, Bool.false_eq_true] at h1 ⊢
        have := ih (o + st.length + 2) m s t (fun d hd' => by
          rw [show o + st.length + 2 + d = o + (st.length + 2 + d) by omega, hf _ (by rw [hlen]; omega)]
          simp only [compile, List.cons_append, List.append_assoc]
          rw [show st.length + 2 + d = (st.length + (d + 1)) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by omega)]
          simp) hd.2 h1
        split at this <;> rename_i heq <;> (try rw [heq])
        · obtain ⟨m', hm', h2⟩ := this
          exact ⟨m', by omega, by rw [hlen]; simpa [Nat.add_assoc] using h2⟩
        · exact this

/-- Every guard jumps to a block whose entry is the guard's address. -/
def GoodTargets (p : Program) (g : List (W × Nat)) : Prop :=
  ∀ t j, (t, j) ∈ g → ∃ b, p.blocks[j]? = some b ∧ b.entry = t

/-- Where a block tail can leave the block: to the dispatcher with the same guest
state, or to another block that starts at the guest PC with the guest running. -/
def TailResult (p : Program) (n : Nat) (s t : State) : Prop :=
  toPpc t = toPpc s ∨ ∃ m < n, ∃ j b s', p.blocks[j]? = some b ∧ b.entry = (toPpc s).pc ∧
    (toPpc s).status = 0 ∧ toPpc s' = toPpc s ∧ RunN p m j 0 s' t

theorem guards_ok (p : Program) (j : Nat) (g : List (W × Nat)) (hg : GoodTargets p g) :
    ∀ base n s t, (∀ d, p.fetch j (base + d) = (guards base g)[d]?) → RunN p n j base s t →
      s.r (.reg x0) = (toPpc s).pc → (toPpc s).status = 0 → TailResult p n s t := by
  induction g with
  | nil =>
    intro base n s t hf h _ _
    left; rw [runN_exit (by simpa [guards] using hf 0) h]
  | cons e g ih =>
    obtain ⟨T, jT⟩ := e
    intro base n s t hf h hx hst
    have f0 := hf 0; have f1 := hf 1; have f2 := hf 2; have f3 := hf 3; have f4 := hf 4
    simp [guards, movi] at f0 f1 f2 f3 f4
    obtain ⟨n1, e1, h1⟩ := runN_data f0 (by rfl) h
    obtain ⟨n2, e2, h2⟩ := runN_data f1 (by rfl) h1
    obtain ⟨n3, e3, h3⟩ := runN_data f2 (by rfl) h2
    have hm : execAll (movi x1 T) s = _ := execAll_movi x1 T s
    simp only [movi, execAll_cons, execAll_nil] at hm
    rw [hm] at h3
    obtain ⟨n4, blk', i', s', e4, hn, h4⟩ := runN_inv f3 (by simp) h3
    simp [next] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    split at h4
    · rename_i heq
      obtain ⟨n5, blk', i', s', e5, hn, h5⟩ := runN_inv f4 (by simp) h4
      simp [next] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨b, hb, he⟩ := hg T jT (by simp)
      right
      exact ⟨n5, by omega, jT, b, _, hb, by rw [he, ← heq, hx], hst, by simp, h5⟩
    · have hf' : ∀ d, p.fetch j (base + 5 + d) = (guards (base + 5) g)[d]? := by
        intro d; rw [Nat.add_assoc, hf (5 + d), Nat.add_comm 5 d]; simp [guards, movi]
      rcases ih (fun t j h => hg t j (by simp [h])) (base + 5) n4 _ t hf' h4
        (by simp [x0, x1, x2, hx]) (by simpa using hst) with h | ⟨m, hm, rest⟩
      · left; simpa using h
      · right; simp only [toPpc_w] at rest; exact ⟨m, by omega, rest⟩

theorem tail_ok (p : Program) (j L : Nat) (g : List (W × Nat)) (hg : GoodTargets p g) (n : Nat)
    (s t : State) (hf : ∀ d, p.fetch j (L + d) = (tail L g)[d]?) (h : RunN p n j L s t) :
    TailResult p n s t := by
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

theorem setCtx_self (s : State) (k : Fin 2048) : setCtx s k (s.ctx k) = s := by
  cases s; simp only [setCtx]; congr; funext i; split <;> simp_all

theorem run_add (img : Image) (a b : Nat) (x : Ppc.State) :
    Ppc.run img (a + b) x = Ppc.run img b (Ppc.run img a x) := by
  induction a generalizing x with
  | zero => simp [Ppc.run]
  | succ a ih => rw [Nat.add_right_comm]; simp only [Ppc.run]; exact ih _

theorem jumps_good (img : Image) (idx : Std.HashMap Nat Nat) (last : W) :
    GoodTargets (recompile img) (jumps img ((rawBlocks img).map Prod.fst).toArray idx last) := by
  intro t jT hm
  simp only [jumps, List.mem_filterMap] at hm
  obtain ⟨t', -, hm⟩ := hm
  split at hm
  · split at hm
    · rename_i he
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨z, hz, rfl⟩ := he
      exact ⟨_, by simp [recompile, hz]; rfl, rfl⟩
    · simp at hm
  · simp at hm

theorem block_facts (img : Image) (j : Nat) (b : Block) (hb : (recompile img).blocks[j]? = some b) :
    ∃ stop len ts, gather img stop len b.entry = some ts ∧
      (itemInstrs (blockItems b.entry ts)).all isData = true ∧
      ∃ g, b.code = (compile 0 (blockItems b.entry ts) ++
          tail (compile 0 (blockItems b.entry ts)).length g).toArray ∧
        GoodTargets (recompile img) g := by
  have hb' := hb
  simp only [recompile, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hb'
  obtain ⟨x, hx, rfl⟩ := hb'
  have hmem := List.mem_of_getElem? hx
  simp only [rawBlocks, List.mem_filterMap, Option.map_eq_some_iff] at hmem
  obtain ⟨pc, -, y, hy, rfl⟩ := hmem
  simp only [rawAt] at hy
  split at hy
  · simp at hy
  · rename_i ts hg
    split at hy
    · rename_i hd
      simp only [Option.some.injEq] at hy
      subst hy
      exact ⟨_, _, ts, hg, hd, _, rfl, jumps_good img _ _⟩
    · simp at hy

theorem chain_ok (img : Image) : ∀ n j b s t, (recompile img).blocks[j]? = some b →
    (toPpc s).pc = b.entry → (toPpc s).status = 0 → RunN (recompile img) n j 0 s t →
    ∃ k, toPpc t = Ppc.run img k (toPpc s) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro j b s t hb hpc hst h
  obtain ⟨stop, len, ts, hg, hd, g, hc, hgood⟩ := block_facts img j b hb
  generalize hit : blockItems b.entry ts = items at hd hc
  have hfc : ∀ d < (compile 0 items).length, (recompile img).fetch j (0 + d) = (compile 0 items)[d]? := by
    intro d hdl
    simp only [Program.fetch, hb, hc, Nat.zero_add, Option.bind_eq_bind, Option.bind_some, List.getElem?_toArray]
    rw [List.getElem?_append_left hdl]
  have hr := runN_items _ j items 0 n s t hfc hd h
  obtain ⟨k, hk⟩ := gather_ok img stop len b.entry ts s hg (by rw [hit]; exact hd) hst
  rw [hit] at hk
  have e0 : toPpc (setCtx s slotPC b.entry) = toPpc s := by
    rw [← hpc]; show toPpc (setCtx s slotPC (s.ctx slotPC)) = _; rw [setCtx_self]
  rw [e0] at hk
  revert hk
  cases hx : execItems items s with
  | inr u =>
    intro hk; rw [hx] at hr; simp only at hr; subst hr
    exact ⟨k, by simpa [outSt] using hk⟩
  | inl u =>
    intro hk; rw [hx] at hr; simp only at hr
    simp only [outSt, Sum.elim_inl, id] at hk
    obtain ⟨m, hm, h'⟩ := hr
    have hf : ∀ d, (recompile img).fetch j ((compile 0 items).length + d) =
        (tail (compile 0 items).length g)[d]? := by
      intro d; simp only [Program.fetch, hb, hc, Option.bind_eq_bind, Option.bind_some, List.getElem?_toArray]
      rw [List.getElem?_append_right (by omega)]; simp
    rcases tail_ok _ j _ g hgood m _ t hf (by simpa using h') with he | ⟨m', hm', j', b', s', hb', hent, hst', hs', h''⟩
    · exact ⟨k, by rw [he, hk]⟩
    · obtain ⟨k', hk'⟩ := ih m' (by omega) j' b' s' t hb' (by rw [hs', hent]) (by rw [hs', hst']) h''
      exact ⟨k + k', by rw [hk', hs', hk, run_add]⟩

theorem recompile_correct : RecompCorrect recompile := by
  intro img j b hb s t hpc hst hr
  obtain ⟨n, h⟩ := run_runN hr
  exact chain_ok img n j b s t hb hpc hst h

end Proof
