import Proof.Block

/-! Execution of block items with an explicit step count. -/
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

end Proof
