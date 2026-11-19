import Impl
import Proof.Bits

/-! Straight-line execution of block code, the algebra of AArch64 state updates, and
how each update changes the guest state that `Spec.toPpc` reads from the context. -/
namespace Proof
open Spec Arm Impl Lemmas

/-! ## Straight-line execution -/

def execAll : List Instr → State → State
  | [], s => s
  | i :: is, s => execAll is ((exec i s).getD s)

@[simp] theorem execAll_nil (s : State) : execAll [] s = s := by cases s <;> rfl
@[simp] theorem execAll_cons (i : Instr) (is : List Instr) (s : State) :
    execAll (i :: is) s = execAll is ((exec i s).getD s) := by rw [execAll]
@[simp] theorem execAll_append (a b : List Instr) (s : State) :
    execAll (a ++ b) s = execAll b (execAll a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => simp [ih]

/-! ## Machine state algebra -/

def setCtx (s : State) (k : Fin 2048) (v : W) : State :=
  { s with ctx := fun i => if i = k then v else s.ctx i }

@[simp] theorem R_idx_val (n : Nat) (h : n ≤ 26 ∧ n ≠ 18) : (R n h).idx.val = n := rfl

@[simp] theorem r_w_same (s : State) (d : Reg) (v : W) : (s.w (.reg d) v).r (.reg d) = v := by
  simp [State.r, State.w]
@[simp] theorem r_w_other (s : State) (d e : Reg) (v : W) (h : d.idx.val ≠ e.idx.val) :
    (s.w (.reg d) v).r (.reg e) = s.r (.reg e) := by
  have : e.idx ≠ d.idx := fun h' => h (by rw [h'])
  simp [State.r, State.w, this]
@[simp] theorem r_zr (s : State) : s.r .zr = 0 := by cases s <;> rfl
@[simp] theorem w_zr (s : State) (v : W) : s.w .zr v = s := by cases s <;> rfl
@[simp] theorem w_w (s : State) (d : Reg) (a b : W) : (s.w (.reg d) a).w (.reg d) b = s.w (.reg d) b := by
  simp only [State.w]; congr 1; funext i; split <;> rfl
@[simp] theorem w_x_same (s : State) (d : Reg) (v : W) : (s.w (.reg d) v).x d.idx = v.setWidth 64 := by
  simp [State.w]

@[simp] theorem w_ctx (s : State) (d : RZ) (v : W) : (s.w d v).ctx = s.ctx := by cases d <;> rfl
@[simp] theorem w_mem (s : State) (d : RZ) (v : W) : (s.w d v).mem = s.mem := by cases d <;> rfl
@[simp] theorem w_n (s : State) (d : RZ) (v : W) : (s.w d v).n = s.n := by cases d <;> rfl
@[simp] theorem w_z (s : State) (d : RZ) (v : W) : (s.w d v).z = s.z := by cases d <;> rfl
@[simp] theorem w_c (s : State) (d : RZ) (v : W) : (s.w d v).c = s.c := by cases d <;> rfl
@[simp] theorem w_v (s : State) (d : RZ) (v : W) : (s.w d v).v = s.v := by cases d <;> rfl

@[simp] theorem wx_r_same (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).r (.reg d) = v.setWidth 32 := by
  simp [State.r, State.wx]
@[simp] theorem wx_r_other (s : State) (d e : Reg) (v : BitVec 64) (h : d.idx.val ≠ e.idx.val) :
    (s.wx d v).r (.reg e) = s.r (.reg e) := by
  have : e.idx ≠ d.idx := fun h' => h (by rw [h'])
  simp [State.r, State.wx, this]
@[simp] theorem wx_x_same (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).x d.idx = v := by
  simp [State.wx]
@[simp] theorem wx_ctx (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem wx_mem (s : State) (d : Reg) (v : BitVec 64) : (s.wx d v).mem = s.mem := by cases s <;> rfl

@[simp] theorem ws_eq (s : State) (d : FReg) (v : Fp.S) : s.ws d v = s.wd d (v.setWidth 64) := rfl
section WdFields
variable (s : State) (d : FReg) (v : Fp.D)
@[simp] theorem wd_ctx : (s.wd d v).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem wd_mem : (s.wd d v).mem = s.mem := by cases s <;> rfl
@[simp] theorem wd_x : (s.wd d v).x = s.x := by cases s <;> rfl
@[simp] theorem wd_n : (s.wd d v).n = s.n := by cases s <;> rfl
@[simp] theorem wd_z : (s.wd d v).z = s.z := by cases s <;> rfl
@[simp] theorem wd_c : (s.wd d v).c = s.c := by cases s <;> rfl
@[simp] theorem wd_v : (s.wd d v).v = s.v := by cases s <;> rfl
@[simp] theorem wd_r (e : RZ) : (s.wd d v).r e = s.r e := by cases e <;> rfl
@[simp] theorem toPpc_wd : toPpc (s.wd d v) = toPpc s := by cases s <;> rfl
end WdFields
@[simp] theorem wx'_ctx (s : State) (d : RZ) (v : BitVec 64) : (s.wx' d v).ctx = s.ctx := by
  cases d <;> cases s <;> rfl
@[simp] theorem wx'_mem (s : State) (d : RZ) (v : BitVec 64) : (s.wx' d v).mem = s.mem := by
  cases d <;> cases s <;> rfl
@[simp] theorem toPpc_wx' (s : State) (d : RZ) (v : BitVec 64) : toPpc (s.wx' d v) = toPpc s := by
  cases d <;> cases s <;> rfl

@[simp] theorem flags_r (s : State) (n z c v : Bool) (d : RZ) : (s.flags n z c v).r d = s.r d := by
  cases d <;> rfl
@[simp] theorem flags_ctx (s : State) (n z c v : Bool) : (s.flags n z c v).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem flags_mem (s : State) (n z c v : Bool) : (s.flags n z c v).mem = s.mem := by cases s <;> rfl
@[simp] theorem flags_n (s : State) (n z c v : Bool) : (s.flags n z c v).n = n := by cases s <;> rfl
@[simp] theorem flags_z (s : State) (n z c v : Bool) : (s.flags n z c v).z = z := by cases s <;> rfl
@[simp] theorem flags_c (s : State) (n z c v : Bool) : (s.flags n z c v).c = c := by cases s <;> rfl
@[simp] theorem flags_v (s : State) (n z c v : Bool) : (s.flags n z c v).v = v := by cases s <;> rfl

@[simp] theorem setCtx_r (s : State) (k : Fin 2048) (v : W) (d : RZ) : (setCtx s k v).r d = s.r d := by
  cases d <;> rfl
@[simp] theorem setCtx_mem (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).mem = s.mem := by cases s <;> rfl
@[simp] theorem setCtx_n (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).n = s.n := by cases s <;> rfl
@[simp] theorem setCtx_z (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).z = s.z := by cases s <;> rfl
@[simp] theorem setCtx_c (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).c = s.c := by cases s <;> rfl
@[simp] theorem setCtx_v (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).v = s.v := by cases s <;> rfl
@[simp] theorem setCtx_same (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).ctx k = v := by
  simp [setCtx]
theorem setCtx_other (s : State) (k j : Fin 2048) (v : W) (h : j ≠ k) : (setCtx s k v).ctx j = s.ctx j := by
  simp [setCtx, h]
@[simp] theorem setCtx_fixed (s : State) (k j : Fin 2048) (v : W) (h : j.val ≠ k.val) :
    (setCtx s k v).ctx j = s.ctx j := setCtx_other s k j v (fun e => h (by rw [e]))

@[simp] theorem gslot_val (i : Fin 32) : (gslot i).val = i.val := rfl
@[simp] theorem fixed_val_lt (i : Fin 32) : i.val < 32 := i.isLt

/-! ## The guest state view -/

@[simp] theorem toPpc_w (s : State) (d : RZ) (v : W) : toPpc (s.w d v) = toPpc s := by cases d <;> rfl
@[simp] theorem toPpc_wx (s : State) (d : Reg) (v : BitVec 64) : toPpc (s.wx d v) = toPpc s := by cases s <;> rfl
@[simp] theorem toPpc_flags (s : State) (n z c v : Bool) : toPpc (s.flags n z c v) = toPpc s := by cases s <;> rfl
@[simp] theorem toPpc_mem (s : State) (m : Mem) : toPpc { s with mem := m } = { toPpc s with mem := m } := by cases s <;> rfl

@[simp] theorem ctx_gslot (s : State) (i : Fin 32) : s.ctx (gslot i) = (toPpc s).gpr i := by cases s <;> rfl
@[simp] theorem ctx_cr (s : State) : s.ctx slotCR = (toPpc s).cr := by cases s <;> rfl
@[simp] theorem ctx_xer (s : State) : s.ctx slotXER = (toPpc s).xer := by cases s <;> rfl
@[simp] theorem ctx_lr (s : State) : s.ctx slotLR = (toPpc s).lr := by cases s <;> rfl
@[simp] theorem ctx_ctr (s : State) : s.ctx slotCTR = (toPpc s).ctr := by cases s <;> rfl
@[simp] theorem ctx_pc (s : State) : s.ctx slotPC = (toPpc s).pc := by cases s <;> rfl
@[simp] theorem ctx_msr (s : State) : s.ctx slotMSR = (toPpc s).msr := by cases s <;> rfl
@[simp] theorem ctx_fpscr (s : State) : s.ctx slotFPSCR = (toPpc s).fpscr := by cases s <;> rfl
@[simp] theorem mem_toPpc (s : State) : s.mem = (toPpc s).mem := by cases s <;> rfl

@[simp] theorem toPpc_setCtx_gpr (s : State) (i : Fin 32) (v : W) :
    toPpc (setCtx s (gslot i) v) = (toPpc s).setGpr i v := by
  simp only [toPpc, setCtx, Ppc.State.setGpr, gslot, Ppc.State.mk.injEq]
  refine ⟨?g, ?p0, ?p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?sr, ?spr, ?_⟩
  case g => funext j; simp only [Fin.ext_iff]
  case p0 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case p1 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case sr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case spr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  all_goals first | trivial | rfl | (rw [if_neg (by simp only [Fin.ext_iff]; omega)])

theorem toPpc_setCtx_fixed (s : State) (k : Fin 2048) (hk : 32 ≤ k.val ∧ k.val ≤ 39) (v : W) :
    toPpc (setCtx s k v) =
      { toPpc s with
        cr := if k.val = 32 then v else (toPpc s).cr,
        xer := if k.val = 33 then v else (toPpc s).xer,
        lr := if k.val = 34 then v else (toPpc s).lr,
        ctr := if k.val = 35 then v else (toPpc s).ctr,
        pc := if k.val = 36 then v else (toPpc s).pc,
        status := if k.val = 37 then v else (toPpc s).status,
        fpscr := if k.val = 38 then v else (toPpc s).fpscr,
        msr := if k.val = 39 then v else (toPpc s).msr } := by
  simp only [toPpc, setCtx, Ppc.State.mk.injEq]
  refine ⟨?g, ?p0, ?p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?sr, ?spr, ?_⟩
  case g => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case p0 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case p1 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case sr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case spr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  all_goals first | trivial | (split <;> split <;> rename_i h1 h2 <;> simp only [Fin.ext_iff] at h1 h2 ⊢ <;> first | rfl | omega)

@[simp] theorem toPpc_setCtx_cr (s : State) (v : W) : toPpc (setCtx s slotCR v) = { toPpc s with cr := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_xer (s : State) (v : W) : toPpc (setCtx s slotXER v) = { toPpc s with xer := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_lr (s : State) (v : W) : toPpc (setCtx s slotLR v) = { toPpc s with lr := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_ctr (s : State) (v : W) : toPpc (setCtx s slotCTR v) = { toPpc s with ctr := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_pc (s : State) (v : W) : toPpc (setCtx s slotPC v) = { toPpc s with pc := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_status (s : State) (v : W) :
    toPpc (setCtx s slotStatus v) = { toPpc s with status := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_fpscr (s : State) (v : W) :
    toPpc (setCtx s slotFPSCR v) = { toPpc s with fpscr := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl
@[simp] theorem toPpc_setCtx_msr (s : State) (v : W) :
    toPpc (setCtx s slotMSR v) = { toPpc s with msr := v } := by
  rw [toPpc_setCtx_fixed _ _ (by decide)]; rfl

@[simp] theorem setCtx_gslot_fixed (s : State) (i : Fin 32) (k : Fin 2048) (hk : 32 ≤ k.val) (v : W) :
    (setCtx s (gslot i) v).ctx k = s.ctx k := by
  apply setCtx_other; intro e; have := congrArg Fin.val e; simp at this; omega


theorem ctx_sprSlot (s : State) (k : Nat) (hk : k < 1024) (h1 : k ≠ 1) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    s.ctx (sprSlot k) = (toPpc s).spr (Fin.ofNat 1024 k) := by
  simp only [sprSlot, toPpc]
  congr 1; simp [Fin.ext_iff, Nat.mod_eq_of_lt hk]; omega

theorem toPpc_setCtx_spr (s : State) (k : Nat) (hk : k < 1024) (h1 : k ≠ 1) (h8 : k ≠ 8) (h9 : k ≠ 9) (v : W) :
    toPpc (setCtx s (sprSlot k) v) = { toPpc s with spr := fun i => if i.val = k then v else (toPpc s).spr i } := by
  have e : sprSlot k = ⟨1024 + k, by omega⟩ := by
    simp only [sprSlot]; simp [Fin.ext_iff]; omega
  rw [e]
  simp only [toPpc, setCtx, Ppc.State.mk.injEq]
  refine ⟨?g, ?p0, ?p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?sr, ?spr, ?_⟩
  case g => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case p0 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case p1 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case sr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case spr => funext j; simp only [Fin.ext_iff]; split <;> split <;> first | rfl | omega
  all_goals first | trivial | (rw [if_neg (by simp only [Fin.ext_iff]; omega)])

theorem ctx_srSlot (s : State) (n : Nat) : s.ctx (srSlot n) = (toPpc s).sr (Fin.ofNat 16 n) := by
  simp only [srSlot, toPpc]; congr 1; simp [Fin.ext_iff]; omega

theorem toPpc_setCtx_sr (s : State) (n : Nat) (hn : n < 16) (v : W) :
    toPpc (setCtx s (srSlot n) v) = { toPpc s with sr := fun i => if i.val = n then v else (toPpc s).sr i } := by
  have e : srSlot n = ⟨40 + n, by omega⟩ := by simp [srSlot, Fin.ext_iff]; omega
  rw [e]
  simp only [toPpc, setCtx, Ppc.State.mk.injEq]
  refine ⟨?g, ?p0, ?p1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?sr, ?spr, ?_⟩
  case g => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case p0 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case p1 => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega), if_neg (by simp only [Fin.ext_iff]; omega)]
  case spr => funext j; rw [if_neg (by simp only [Fin.ext_iff]; omega)]
  case sr => funext j; simp only [Fin.ext_iff]; split <;> split <;> first | rfl | omega
  all_goals first | trivial | (rw [if_neg (by simp only [Fin.ext_iff]; omega)])

def setMem (s : State) (m : Mem) : State := { s with mem := m }

@[simp] theorem setMem_r (s : State) (m : Mem) (d : RZ) : (setMem s m).r d = s.r d := by cases d <;> rfl
@[simp] theorem setMem_ctx (s : State) (m : Mem) : (setMem s m).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem setMem_mem (s : State) (m : Mem) : (setMem s m).mem = m := by cases s <;> rfl
@[simp] theorem toPpc_setMem (s : State) (m : Mem) : toPpc (setMem s m) = { toPpc s with mem := m } := by
  cases s <;> rfl
@[simp] theorem setCtx_setMem (s : State) (m : Mem) (k : Fin 2048) (v : W) :
    setCtx (setMem s m) k v = setMem (setCtx s k v) m := by cases s <;> rfl

attribute [simp] load32 store32

@[simp] theorem loadB (m : Mem) (a : W) : loadLE .b m a = (Mem.read8 m a).setWidth 32 := by
  simp only [loadLE, Mem.read8]
@[simp] theorem storeB (m : Mem) (a v : W) : storeLE .b m a v = Mem.write8 m a (v.extractLsb' 0 8) := by
  simp only [storeLE]

end Proof
