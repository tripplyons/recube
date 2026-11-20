import Proof.Translate

/-! Straight-line block code and block items. -/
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
    trItems0 pc t last = ((if last then movi x3 pc ++ [Instr.strC (.reg x3) slotPC] else []) ++ t.pre).map .op ++
      (guardItems pc t ++ (if last then t.body else preOf t.body).map .op) := by
  rcases t with ⟨pre, g, body, fp⟩; cases g <;> simp [trItems0, guardItems]

theorem step_eq (img : Image) (x : Ppc.State) (w : W) (hw : img.fetch x.pc = some w) (hs : x.status = 0) :
    Ppc.step img x = Ppc.exec w x := by
  simp only [Ppc.step, hs, ne_eq, not_true_eq_false, if_false, hw]

theorem stop_eq (x : Ppc.State) (pc : W) (hp : x.pc = pc) : { x with pc := pc, status := 3 } = x.external := by
  subst hp; rfl

/-- With MSR[FP] set, or for an instruction that does not use floating point, `exec`
is `execCore`. -/
theorem exec_core (w : W) (x : Ppc.State) (h : Ppc.usesFp w = true → x.fpOn = true) :
    Ppc.exec w x = Ppc.execCore w x := by
  unfold Ppc.exec
  by_cases hu : Ppc.usesFp w = true
  · simp [hu, h hu]
  · simp [hu]

theorem fpOn_setPC (s : State) (pc : W) : (toPpc (setCtx s slotPC pc)).fpOn = (toPpc s).fpOn := by
  show ((setCtx s slotPC pc).ctx 39).getLsbD 13 = (s.ctx 39).getLsbD 13
  rw [setCtx_fixed _ _ _ _ (by decide)]

end Proof
