import Proof.Fp

/-! Editable. Paired-single arithmetic, moves and merges (opcode 4). -/

namespace Proof
open Spec Arm Impl Lemmas

/-- The value one slot of a paired-single A-form computes. -/
def psVal (k : Nat) (A B C : Fp.D) : Fp.D :=
  match k with
  | 18 => Fp.roundS (Fp.div A B)
  | 20 => Fp.roundS (Fp.sub A B)
  | 21 => Fp.roundS (Fp.add A B)
  | 25 => Fp.roundS (Fp.mul A C)
  | 28 => Fp.roundS (Fp.fma A C (Fp.neg B))
  | 29 => Fp.roundS (Fp.fma A C B)
  | 30 => Ppc.negNum (Fp.roundS (Fp.fma A C (Fp.neg B)))
  | 31 => Ppc.negNum (Fp.roundS (Fp.fma A C B))
  | 23 => Ppc.fsel A B C
  | 26 => Fp.roundS (Fp.div Fp.one (Fp.sqrt B))
  | 24 => Fp.roundS (Fp.div Fp.one B)
  | _ => 0

def psel (t : Ppc.State) (i : Fin 32) (one : Bool) : Fp.D := if one then t.ps1 i else t.ps0 i

@[simp] theorem exec_ldS (d : FReg) (i : Fin 32) (one : Bool) (s : State) :
    exec (ldS d i one) s = some (s.wd d (psel (toPpc s) i one)) := by
  cases one <;> simp [ldS, psel, ldF]

set_option hygiene false in
macro "pssimp" : tactic => `(tactic| (simp [State.rs, Cond.holds,
  FOp1.apply, FOp2.apply, FOp3.apply, roundS0, negNum0, oneD, ldF, stF, stF1, rA, rB, rC, rD, advance,
  Ppc.State.next, Ppc.State.setPs0, Ppc.State.setPs, Fp.roundS, Ppc.negNum, Ppc.setCrBit, Ppc.setCrField,
  cmp_self_un, lsl0, LogOp.apply64, Shift.apply64, LogOp.setsFlags, Fp.one, fsel_flags, psVal]))

theorem psCore_ok (k : Nat) (a b c : Fin 32) (sa sb sc : Bool) (code : List Instr)
    (h : psCore k (ldS 0 a sa) (ldS 1 b sb) (ldS 2 c sc) = some code) (t : State) :
    toPpc (execAll code t) = toPpc t ∧ (execAll code t).d 4 = t.d 4 ∧
    (execAll code t).d 0 = psVal k (psel (toPpc t) a sa) (psel (toPpc t) b sb) (psel (toPpc t) c sc) := by
  unfold psCore at h
  split at h <;> (try simp at h) <;> (try subst h) <;> refine ⟨?_, ?_, ?_⟩ <;> pssimp

/-- Slot code: leaves the guest view and d4 alone and computes `f` of the view into d0. -/
def SlotOk (code : List Instr) (f : Ppc.State → Fp.D) : Prop :=
  ∀ t, toPpc (execAll code t) = toPpc t ∧ (execAll code t).d 4 = t.d 4 ∧ (execAll code t).d 0 = f (toPpc t)

theorem psSlot_ok (w : W) (k : Nat) (sa sb sc : Bool) (code : List Instr) (h : psSlot w k sa sb sc = some code) :
    SlotOk code (fun t => psVal k (psel t (rA w) sa) (psel t (rB w) sb) (psel t (rC w) sc)) :=
  fun t => psCore_ok k _ _ _ sa sb sc code h t

theorem psBoth_ok (w : W) (s0 s1 : List Instr) (f0 f1 : Ppc.State → Fp.D)
    (h0 : SlotOk s0 f0) (h1 : SlotOk s1 f1) (s : State) :
    toPpc (execAll (psBoth w s0 s1) s) = ((toPpc s).setPs (rD w) (f0 (toPpc s)) (f1 (toPpc s))).next := by
  unfold psBoth
  simp only [execAll_append]
  obtain ⟨a0, -, a2⟩ := h0 s
  generalize execAll s0 s = t0 at a0 a2
  have b := h1 (execAll [.fop1 .mov 4 0] t0)
  have e0 : toPpc (execAll [.fop1 .mov 4 0] t0) = toPpc s := by simp [a0]
  have e4 : (execAll [.fop1 .mov 4 0] t0).d 4 = f0 (toPpc s) := by simp [a2, a0, FOp1.apply]
  rw [e0, e4] at b
  obtain ⟨b0, b4, b2⟩ := b
  generalize execAll s1 _ = t1 at b0 b4 b2
  pssimp
  simp [b0, b4, b2]

theorem both_some (w : W) (o0 o1 : Option (List Instr)) (body : List Instr)
    (h : (do let x ← o0; let y ← o1; pure (psBoth w x y)) = some body) :
    ∃ x y, o0 = some x ∧ o1 = some y ∧ body = psBoth w x y := by
  cases o0 <;> cases o1 <;> simp_all

theorem slotR_ok (c : Fin 32) (one : Bool) :
    SlotOk ([ldS 0 c one] ++ roundS0) (fun t => Fp.roundS (psel t c one)) := by
  intro t; refine ⟨?_, ?_, ?_⟩ <;> pssimp

set_option hygiene false in
macro "slot" hx:ident p:ident : tactic => `(tactic| first
  | have $p := psSlot_ok _ _ _ _ _ _ $hx
  | (simp only [Option.some.injEq] at $hx:ident; subst $hx:ident; have $p := slotR_ok _ _))

theorem paired_ok (w : W) (s : State) (hop : fld w 0 5 = 4) (c : List Instr) (h : Impl.paired w = some c) :
    toPpc (execAll c s) = Ppc.exec w (toPpc s) := by
  unfold Impl.paired at h
  have h31 : ¬ fld w 31 31 = 1 := by intro h1; simp [h1] at h
  simp only [h31, if_false] at h
  simp only [Ppc.exec, hop, Ppc.paired, h31, if_false]
  generalize hk : fld w 26 30 = k at h ⊢
  split at h <;> rename_i hm
  all_goals first
    | (obtain ⟨x, y, hx, hy, rfl⟩ := both_some w _ _ _ h
       first
         | rw [psBoth_ok w x y _ _ (psSlot_ok _ _ _ _ _ _ hx) (psSlot_ok _ _ _ _ _ _ hy)]
         | (simp only [Option.some.injEq] at hy; subst hy
            rw [psBoth_ok w x _ _ _ (psSlot_ok _ _ _ _ _ _ hx) (slotR_ok _ _)])
         | (simp only [Option.some.injEq] at hx; subst hx
            rw [psBoth_ok w _ y _ _ (slotR_ok _ _) (psSlot_ok _ _ _ _ _ _ hy)])
       simp [psVal, psel, rA, rB, rC, rD]; done)
    | skip
  split
  all_goals first
    | (exfalso; simp_all; done)
    | skip
  generalize hj : fld w 21 30 = j at h ⊢
  split at h <;> (try simp at h) <;> (try subst h) <;>
    simp [psBoth, needEnv, Ppc.State.external, execAll_append, State.rs, FOp1.apply, ldF, stF, stF1, rA, rB, rD, advance, Ppc.State.next, Ppc.State.setPs, lsl0, psel]

end Proof
