import Proof.Trans

/-! Editable. Straight-line block code. -/
namespace Proof
open Spec Arm Impl

theorem next_data (ins : Instr) (h : isData ins = true) (blk i : Nat) (s : State) :
    next ins blk i s = some (blk, i + 1, (exec ins s).getD s) := by
  cases ins <;> simp_all [isData, next, exec]

theorem exec_ctx_keep (i : Instr) (k : Fin 2048) (hd : isData i = true) (hw : writesSlot k i = false)
    (s : State) : ((exec i s).getD s).ctx k = s.ctx k := by
  cases i <;> simp only [isData, writesSlot, Bool.false_eq_true, beq_eq_false_iff_ne, ne_eq] at hd hw <;>
    simp only [exec, Option.getD_some] <;> (try split) <;> (try simp [State.flags]) <;>
    (try exact absurd (Eq.symm ‹_›) hw)
  all_goals first | (exfalso; omega) | (intro h; exfalso; omega)

theorem execAll_ctx_keep (l : List Instr) (k : Fin 2048) (hd : l.all isData = true)
    (hw : l.all (fun i => !writesSlot k i) = true) (s : State) : (execAll l s).ctx k = s.ctx k := by
  induction l generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd hw
    rw [execAll_cons, ih hd.2 hw.2, exec_ctx_keep i k hd.1 (by simpa using hw.1)]

theorem exec_setCtx_comm (i : Instr) (k : Fin 2048) (v : W) (hd : isData i = true) (hw : writesSlot k i = false)
    (hr : readsSlot k i = false) (s : State) :
    (exec i (setCtx s k v)).getD (setCtx s k v) = setCtx ((exec i s).getD s) k v := by
  cases i <;> simp only [isData, writesSlot, readsSlot, Bool.false_eq_true, beq_eq_false_iff_ne, ne_eq] at hd hw hr <;>
    simp only [exec, Option.getD_some] <;> (try split) <;> simp_all [-mem_toPpc]
  all_goals first
    | rw [setCtx_other _ _ _ _ hr]
    | (rw [setCtx_fixed _ _ _ _ (by simp only [ne_eq]; omega), setCtx_fixed _ _ _ _ (by simp only [ne_eq]; omega)])
    | (simp only [setCtx]; done)
    | (simp only [setCtx]; congr 1; funext i; split <;> split <;> simp_all; done)
    | (simp only [setCtx]; congr 1; funext i; split <;> (try split) <;> (try split) <;> (try intro he) <;> simp_all [Fin.ext_iff] <;> omega)

theorem execAll_setCtx_comm (l : List Instr) (k : Fin 2048) (v : W) (hd : l.all isData = true)
    (hn : l.all (fun i => !writesSlot k i && !readsSlot k i) = true) (s : State) :
    execAll l (setCtx s k v) = setCtx (execAll l s) k v := by
  induction l generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hd hn
    rw [execAll_cons, execAll_cons, exec_setCtx_comm i k v hd.1 hn.1.1 hn.1.2, ih hd.2 hn.2]

theorem pcFree_parts (l : List Instr) (h : pcFree l = true) :
    l.all (fun i => !writesSlot slotPC i && !readsSlot slotPC i) = true ∧
    l.all (fun i => !writesSlot slotStatus i) = true := by
  simp only [pcFree, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨List.all_eq_true.mpr fun x hx => ?_, List.all_eq_true.mpr fun x hx => ?_⟩ <;>
    have := h x hx <;> simp_all

theorem chainable_split (body : List Instr) (hc : chainable body = true) :
    body = preOf body ++ advance ∧ pcFree (preOf body) = true := by
  simp only [chainable, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  refine ⟨?_, h2⟩
  have := List.take_append_drop (body.length - 3) body
  rw [h1] at this; exact this.symm

theorem advance_toPpc (y : State) : toPpc (execAll advance y) = { toPpc y with pc := (toPpc y).pc + 4 } := by
  simp [advance]

theorem holds_not (c : Cond) (s : State) : c.not.holds s = !c.holds s := by
  cases c <;> simp [Cond.not, Cond.holds] <;> cases s.n <;> cases s.v <;> rfl

@[simp] theorem holds_setCtx (c : Cond) (s : State) (k : Fin 2048) (v : W) :
    c.holds (setCtx s k v) = c.holds s := by
  cases c <;> simp [Cond.holds]

/-! ## Block items -/

/-- Run block items: `inl` continues with a state, `inr` stops with a state. -/
def execItems : List Item → State → State ⊕ State
  | [], s => .inl s
  | .op i :: r, s => execItems r ((exec i s).getD s)
  | .exitIf c stub :: r, s => if c.holds s then .inr (execAll stub s) else execItems r s

/-- The final state of an item run. -/
def outSt : State ⊕ State → State := Sum.elim id id

theorem execItems_append (a b : List Item) (s : State) :
    execItems (a ++ b) s = (match execItems a s with | .inl u => execItems b u | .inr u => .inr u) := by
  induction a generalizing s with
  | nil => rfl
  | cons it r ih =>
    cases it with
    | op i => simp only [List.cons_append, execItems, ih]
    | exitIf c st => simp only [List.cons_append, execItems]; split <;> simp [ih]

@[simp] theorem execItems_ops (l : List Instr) (s : State) : execItems (l.map .op) s = .inl (execAll l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i r ih => simp [execItems, ih]

@[simp] theorem itemInstrs_append (a b : List Item) : itemInstrs (a ++ b) = itemInstrs a ++ itemInstrs b := by
  induction a with
  | nil => rfl
  | cons it r ih => cases it <;> simp [itemInstrs, ih]

@[simp] theorem itemInstrs_ops (l : List Instr) : itemInstrs (l.map .op) = l := by
  induction l with
  | nil => rfl
  | cons i r ih => simp [itemInstrs, ih]

theorem stub_toPpc (pc : W) (z : State) :
    toPpc (execAll (stub pc) z) = { toPpc z with pc := pc, status := 3 } := by
  simp [stub]

/-- The guard items of an instruction at `pc`. -/
def guardItems (pc : W) (t : Tr) : List Item :=
  match t.guard with | some c => [.exitIf c (stub pc)] | none => []

theorem guard_run (pc : W) (t : Tr) (z : State) (r : List Item) :
    execItems (guardItems pc t ++ r) z =
      (match t.guard with
       | some c => if c.holds z then .inr (execAll (stub pc) z) else execItems r z
       | none => execItems r z) := by
  unfold guardItems; split <;> simp [execItems]

theorem trItems_eq (pc : W) (t : Tr) (last : Bool) :
    trItems pc t last = ((if last then movi x3 pc ++ [Instr.strC (.reg x3) slotPC] else []) ++ t.pre).map .op ++
      (guardItems pc t ++ (if last then t.body else preOf t.body).map .op) := by
  rcases t with ⟨pre, g, body⟩; cases g <;> simp [trItems, guardItems]

theorem step_eq (img : Image) (x : Ppc.State) (w : W) (hw : img.fetch x.pc = some w) (hs : x.status = 0) :
    Ppc.step img x = Ppc.exec w x := by
  simp only [Ppc.step, hs, ne_eq, not_true_eq_false, if_false, hw]

theorem stop_eq (x : Ppc.State) (pc : W) (hp : x.pc = pc) : { x with pc := pc, status := 3 } = x.external := by
  subst hp; rfl

/-- The last instruction of a block. -/
theorem last_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hw : img.fetch pc = some w)
    (s : State) (hst : (toPpc s).status = 0) :
    toPpc (outSt (execItems (trItems pc t true) s)) = Ppc.run img 1 (toPpc (setCtx s slotPC pc)) := by
  rw [trItems_eq]
  simp only [↓reduceIte]
  rw [execItems_append, execItems_ops]
  simp only
  rw [guard_run]
  simp only [execAll_append, execAll_movi, execAll_cons, execAll_nil, exec_strC, Option.getD_some, r_w_same]
  generalize hy : setCtx (s.w (.reg x3) pc) slotPC pc = y
  have ey : toPpc y = toPpc (setCtx s slotPC pc) := by rw [← hy]; simp
  have hstep : Ppc.run img 1 (toPpc (setCtx s slotPC pc)) = Ppc.exec w (toPpc y) := by
    simp only [Ppc.run]; rw [ey, step_eq img _ w (by simpa using hw) (by simpa using hst)]
  rw [hstep]
  cases hg : t.guard with
  | some c =>
    simp only
    by_cases hc : c.holds (execAll t.pre y) = true
    · simp only [hc, if_true, outSt, Sum.elim_inr, id, stub_toPpc, ht.view]
      rw [ht.stop c y hg hc, stop_eq]; rw [ey]; simp
    · simp only [hc, Bool.false_eq_true, if_false, execItems_ops, outSt, Sum.elim_inl, id]
      exact ht.go y (fun c' hc' => by rw [hg] at hc'; cases hc'; simpa using hc)
  | none =>
    simp only [execItems_ops, outSt, Sum.elim_inl, id]
    exact ht.go y (fun c' hc' => by rw [hg] at hc'; cases hc')

theorem run_succ (img : Image) (k : Nat) (x : Ppc.State) : Ppc.run img (k + 1) x = Ppc.run img k (Ppc.step img x) := rfl

theorem gather_ne_nil (img : Image) (stop : W → Bool) (n : Nat) (pc : W) (ts : List Tr)
    (h : gather img stop n pc = some ts) : ts ≠ [] := by
  cases n with
  | zero => simp [gather] at h
  | succ n =>
    simp only [gather] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h
    · split at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp
    · simp only [Option.some.injEq] at h; subst h; simp

theorem blockItems_cons (pc : W) (t : Tr) (ts : List Tr) (h : ts ≠ []) :
    blockItems pc (t :: ts) = trItems pc t false ++ blockItems (pc + 4) ts := by
  cases ts with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem stub_data (pc : W) (t : Tr) : (itemInstrs (guardItems pc t)).all isData = true := by
  unfold guardItems; split <;> simp [itemInstrs, stub, movi, isData]

/-- A guest instruction that is not the last of its block. -/
theorem cont_ok (img : Image) (pc w : W) (t : Tr) (ht : TrOk w t) (hw : img.fetch pc = some w)
    (hct : chainableTr t = true) (rest : List Item) (s : State) (hst : (toPpc s).status = 0)
    (hd : (itemInstrs (trItems pc t false ++ rest)).all isData = true)
    (ih : ∀ z : State, (toPpc z).status = 0 → (itemInstrs rest).all isData = true →
      ∃ k, toPpc (outSt (execItems rest z)) = Ppc.run img k (toPpc (setCtx z slotPC (pc + 4)))) :
    ∃ k, toPpc (outSt (execItems (trItems pc t false ++ rest) s)) =
      Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  simp only [chainableTr, Bool.and_eq_true] at hct
  obtain ⟨hsplit, hpf⟩ := chainable_split t.body hct.1
  obtain ⟨hpre1, hpre2⟩ := pcFree_parts t.pre hct.2
  obtain ⟨hb1, hb2⟩ := pcFree_parts _ hpf
  rw [trItems_eq] at hd ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc] at hd ⊢
  simp only [itemInstrs_append, itemInstrs_ops, List.all_append, Bool.and_eq_true] at hd
  obtain ⟨hd1, -, hd3, hd4⟩ := hd
  rw [execItems_append, execItems_ops]
  simp only
  rw [guard_run]
  generalize hz : execAll t.pre s = z
  have hcomm : execAll t.pre (setCtx s slotPC pc) = setCtx z slotPC pc := by
    rw [← hz]; exact execAll_setCtx_comm _ _ _ hd1 hpre1 s
  have hstep : Ppc.step img (toPpc (setCtx s slotPC pc)) = Ppc.exec w (toPpc (setCtx s slotPC pc)) :=
    step_eq img _ w (by simpa using hw) (by simpa using hst)
  have cont : (∀ c, t.guard = some c → c.holds z = false) →
      ∃ k, toPpc (outSt (execItems (List.map Item.op (preOf t.body) ++ rest) z)) =
        Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
    intro hg
    rw [execItems_append, execItems_ops]
    simp only
    generalize hz' : execAll (preOf t.body) z = z'
    have hs' : (toPpc z').status = 0 := by
      show z'.ctx 37 = 0
      rw [← hz', ← hz, execAll_ctx_keep _ slotStatus hd3 hb2, execAll_ctx_keep _ slotStatus hd1 hpre2]
      exact hst
    obtain ⟨k, hk⟩ := ih z' hs' hd4
    refine ⟨k + 1, ?_⟩
    rw [hk, run_succ, hstep]
    congr 1
    have hgo := ht.go (setCtx s slotPC pc) (fun c hc => by rw [hcomm, holds_setCtx]; exact hg c hc)
    rw [← hgo, hcomm]
    conv => rhs; rw [hsplit]
    rw [execAll_append, execAll_setCtx_comm _ _ _ hd3 hb1, hz', advance_toPpc]
    simp
  cases hg : t.guard with
  | none => exact cont (fun c hc => by rw [hg] at hc; cases hc)
  | some c =>
    simp only
    by_cases hc : c.holds z = true
    · simp only [hc, if_true, outSt, Sum.elim_inr, id, stub_toPpc]
      refine ⟨1, ?_⟩
      simp only [Ppc.run, hstep]
      rw [ht.stop c (setCtx s slotPC pc) hg (by rw [hcomm, holds_setCtx]; exact hc), ← hz, ht.view]
      simp [Ppc.State.external]
    · simp only [hc, Bool.false_eq_true, if_false]
      exact cont (fun c' hc' => by rw [hg] at hc'; cases hc'; simpa using hc)

theorem gather_ok (img : Image) (stop : W → Bool) (n : Nat) : ∀ (pc : W) (ts : List Tr) (s : State),
    gather img stop n pc = some ts → (itemInstrs (blockItems pc ts)).all isData = true → (toPpc s).status = 0 →
    ∃ k, toPpc (outSt (execItems (blockItems pc ts) s)) = Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
  induction n with
  | zero => intro pc ts s h; simp [gather] at h
  | succ n ih =>
    intro pc ts s h hd hst
    simp only [gather] at h
    cases hw : img.fetch pc with
    | none => simp [hw] at h
    | some w =>
      cases ht : translate w with
      | none => simp [hw, ht] at h
      | some t =>
        have hok := translate_ok w t ht
        simp only [hw, ht] at h
        have single : ts = [t] → ∃ k, toPpc (outSt (execItems (blockItems pc ts) s)) =
            Ppc.run img k (toPpc (setCtx s slotPC pc)) := by
          intro e; subst e; exact ⟨1, last_ok img pc w t hok hw s hst⟩
        by_cases hc : (chainableTr t && !stop (pc + 4)) = true
        · rw [if_pos hc] at h
          cases hg : gather img stop n (pc + 4) with
          | none => simp only [hg, Option.some.injEq] at h; exact single h.symm
          | some ts' =>
            simp only [hg, Option.some.injEq] at h
            subst h
            rw [blockItems_cons _ _ _ (gather_ne_nil _ _ _ _ _ hg)] at hd ⊢
            simp only [Bool.and_eq_true] at hc
            exact cont_ok img pc w t hok hw hc.1 _ s hst hd (fun z hz hdz => ih (pc + 4) ts' z hg hdz hz)
        · rw [if_neg hc] at h
          simp only [Option.some.injEq] at h
          exact single h.symm

end Proof
