import Impl
import Proof.Bits

/-! Editable. Proof that `Impl.recompile` meets `Spec.RecompCorrect`. -/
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

/-! ## Helper functions -/

attribute [simp] LogOp.apply LogOp.setsFlags Shift.apply AShift.toShift CselOp.alt Cond.holds

@[simp] theorem awc_add (a b : W) : (addWithCarry a b false).1 = a + b := by
  rw [awc_fst]; simp
@[simp] theorem awc_sub (a b : W) : (addWithCarry a (~~~b) true).1 = a - b := by
  rw [awc_fst]; simp only [if_true]
  rw [← add_not_add_one]

@[simp] theorem fin_lit (n i : Nat) [NeZero n] :
    (no_index (@OfNat.ofNat (Fin n) i Fin.instOfNat) : Nat) = i % n := rfl

theorem awc_comm (a b : W) (c : Bool) : addWithCarry a b c = addWithCarry b a c := by
  simp only [addWithCarry, Nat.add_comm a.toNat b.toNat, Int.add_comm a.toInt b.toInt]

@[simp high] theorem addCarry_not_left (a b : W) (c : Bool) :
    Ppc.addCarry (~~~a) b c = ((addWithCarry b (~~~a) c).1, (addWithCarry b (~~~a) c).2.2.2.1) := by
  rw [awc_comm]; rfl

@[simp] theorem addCarry_eq (a b : W) (c : Bool) :
    Ppc.addCarry a b c = ((addWithCarry a b c).1, (addWithCarry a b c).2.2.2.1) := rfl
@[simp] theorem awc_not_fst (a b : W) : (addWithCarry (~~~a) b true).1 = b - a := by
  rw [awc_fst]; simp only [if_true]; rw [← add_not_add_one]; ac_rfl
theorem awc_c_comm (a b : W) (c : Bool) : (addWithCarry a b c).2.2.2.1 = (addWithCarry b a c).2.2.2.1 := by
  simp only [addWithCarry]; rw [Nat.add_comm a.toNat]
@[simp] theorem awc_not_c (a b : W) : (addWithCarry (~~~a) b true).2.2.2.1 = (addWithCarry b (~~~a) true).2.2.2.1 :=
  awc_c_comm _ _ _

section PpcFields
variable (t : Ppc.State) (i : Fin 32) (v : W)
@[simp] theorem setGpr_gpr : (t.setGpr i v).gpr = fun j => if j = i then v else t.gpr j := by cases t <;> rfl
@[simp] theorem setGpr_cr : (t.setGpr i v).cr = t.cr := by cases t <;> rfl
@[simp] theorem setGpr_xer : (t.setGpr i v).xer = t.xer := by cases t <;> rfl
@[simp] theorem setGpr_lr : (t.setGpr i v).lr = t.lr := by cases t <;> rfl
@[simp] theorem setGpr_ctr : (t.setGpr i v).ctr = t.ctr := by cases t <;> rfl
@[simp] theorem setGpr_pc : (t.setGpr i v).pc = t.pc := by cases t <;> rfl
@[simp] theorem setGpr_status : (t.setGpr i v).status = t.status := by cases t <;> rfl
@[simp] theorem setGpr_mem : (t.setGpr i v).mem = t.mem := by cases t <;> rfl
@[simp] theorem setGpr_ps0 : (t.setGpr i v).ps0 = t.ps0 := by cases t <;> rfl
@[simp] theorem setGpr_ps1 : (t.setGpr i v).ps1 = t.ps1 := by cases t <;> rfl
@[simp] theorem setGpr_fpscr : (t.setGpr i v).fpscr = t.fpscr := by cases t <;> rfl
@[simp] theorem setGpr_msr : (t.setGpr i v).msr = t.msr := by cases t <;> rfl
@[simp] theorem setGpr_sr : (t.setGpr i v).sr = t.sr := by cases t <;> rfl
@[simp] theorem setGpr_spr : (t.setGpr i v).spr = t.spr := by cases t <;> rfl
end PpcFields

@[simp] theorem setCa_norm (x : W) (c : Bool) :
    (if c = true then x ||| 536870912#32 else x &&& 3758096383#32) =
      x &&& 3758096383#32 ||| (if c = true then 1#32 else 0#32) <<< 29 := by
  have := setCa_eq x c
  exact this

@[simp] theorem setCtx_x (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).x = s.x := by cases s <;> rfl
@[simp] theorem setCtx_d (s : State) (k : Fin 2048) (v : W) : (setCtx s k v).d = s.d := by cases s <;> rfl
@[simp] theorem setCtx_rx (s : State) (k : Fin 2048) (v : W) (e : RZ) : (setCtx s k v).rx e = s.rx e := by
  cases e <;> rfl
@[simp] theorem setCtx_rs (s : State) (k : Fin 2048) (v : W) (n : FReg) : (setCtx s k v).rs n = s.rs n := by
  cases s <;> rfl
@[simp] theorem setCtx_wd (s : State) (k : Fin 2048) (v : W) (d : FReg) (x : Fp.D) :
    setCtx (s.wd d x) k v = (setCtx s k v).wd d x := by cases s <;> rfl
@[simp] theorem setCtx_wx' (s : State) (k : Fin 2048) (v : W) (d : RZ) (x : BitVec 64) :
    setCtx (s.wx' d x) k v = (setCtx s k v).wx' d x := by cases d <;> cases s <;> rfl
@[simp] theorem setCtx_w (s : State) (k : Fin 2048) (v : W) (d : RZ) (x : W) :
    setCtx (s.w d x) k v = (setCtx s k v).w d x := by cases d <;> rfl
@[simp] theorem setCtx_wx (s : State) (k : Fin 2048) (v : W) (d : Reg) (x : BitVec 64) :
    setCtx (s.wx d x) k v = (setCtx s k v).wx d x := by cases s <;> rfl
@[simp] theorem setCtx_flags (s : State) (k : Fin 2048) (v : W) (n z c o : Bool) :
    setCtx (s.flags n z c o) k v = (setCtx s k v).flags n z c o := by cases s <;> rfl
@[simp] theorem setCtx_setCtx (s : State) (k : Fin 2048) (a b : W) : setCtx (setCtx s k a) k b = setCtx s k b := by
  simp only [setCtx]; congr 1; funext i; split <;> rfl

@[simp] theorem shr31' (v : W) : v >>> 31 = if v[31] then 1 else 0 := by
  have := shr31 v; simpa using this
@[simp] theorem sub28_mod (f : Nat) : (28 - 4 * f) % 32 = 28 - 4 * f := Nat.mod_eq_of_lt (by omega)

/-! ## One lemma per instruction form -/

section ExecLemmas
variable (s : State)

@[simp] theorem exec_movz (d : Reg) (imm : BitVec 16) (hw : Bool) :
    exec (.movz d imm hw) s = some (s.w (.reg d) (imm.setWidth 32 <<< (if hw then 16 else 0))) := by rw [exec]; try rfl
@[simp] theorem exec_movk (d : Reg) (imm : BitVec 16) (hw : Bool) :
    exec (.movk d imm hw) s = some (s.w (.reg d)
      ((s.r (.reg d) &&& ~~~((0xFFFF : W) <<< (if hw then 16 else 0))) ||| (imm.setWidth 32 <<< (if hw then 16 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_addImm (d n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.addImm d n imm sh) s = some (s.w (.reg d) (s.r (.reg n) + (imm.setWidth 32 <<< (if sh then 12 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_subImm (d n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.subImm d n imm sh) s = some (s.w (.reg d) (s.r (.reg n) - (imm.setWidth 32 <<< (if sh then 12 else 0)))) := by rw [exec]; try rfl
@[simp] theorem exec_subsImm (d : RZ) (n : Reg) (imm : BitVec 12) (sh : Bool) :
    exec (.subsImm d n imm sh) s =
      let p := addWithCarry (s.r (.reg n)) (~~~(imm.setWidth 32 <<< (if sh then 12 else 0))) true
      some ((s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by rw [exec]; try rfl
@[simp] theorem exec_addReg (fl : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32) :
    exec (.addReg fl d n m sh amt) s =
      let p := addWithCarry (s.r n) (sh.toShift.apply (s.r m) amt.val) false
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_subReg (fl : Bool) (d n m : RZ) (sh : AShift) (amt : Fin 32) :
    exec (.subReg fl d n m sh amt) s =
      let p := addWithCarry (s.r n) (~~~(sh.toShift.apply (s.r m) amt.val)) true
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_adc (fl : Bool) (d n m : RZ) :
    exec (.adc fl d n m) s =
      let p := addWithCarry (s.r n) (s.r m) s.c
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_sbc (fl : Bool) (d n m : RZ) :
    exec (.sbc fl d n m) s =
      let p := addWithCarry (s.r n) (~~~(s.r m)) s.c
      some (if fl then (s.w d p.1).flags p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 else s.w d p.1) := by rw [exec]; try rfl
@[simp] theorem exec_log (op : LogOp) (d n m : RZ) (sh : Shift) (amt : Fin 32) :
    exec (.log op d n m sh amt) s =
      let r := op.apply (s.r n) (sh.apply (s.r m) amt.val)
      some (if op.setsFlags then (s.w d r).flags r.msb (decide (r = 0)) false false else s.w d r) := by rw [exec]; try rfl
@[simp] theorem exec_shiftv (sh : Shift) (d n m : RZ) :
    exec (.shiftv sh d n m) s = some (s.w d (sh.apply (s.r n) ((s.r m).toNat % 32))) := by rw [exec]; try rfl
@[simp] theorem exec_csel (op : CselOp) (d n m : RZ) (c : Cond) :
    exec (.csel op d n m c) s = some (s.w d (if c.holds s then s.r n else op.alt (s.r m))) := by rw [exec]; try rfl
@[simp] theorem exec_madd (d n m a : RZ) : exec (.madd d n m a) s = some (s.w d (s.r a + s.r n * s.r m)) := by rw [exec]; try rfl
@[simp] theorem exec_smull (d : Reg) (n m : RZ) :
    exec (.smull d n m) s = some (s.wx d (BitVec.ofInt 64 ((s.r n).toInt * (s.r m).toInt))) := by rw [exec]; try rfl
@[simp] theorem exec_umull (d : Reg) (n m : RZ) :
    exec (.umull d n m) s = some (s.wx d (BitVec.ofNat 64 ((s.r n).toNat * (s.r m).toNat))) := by rw [exec]; try rfl
@[simp] theorem exec_lsr64 (d n : Reg) (amt : Fin 64) :
    exec (.lsr64 d n amt) s = some (s.wx d (s.x n.idx >>> amt.val)) := by rw [exec]; try rfl
@[simp] theorem exec_udiv (d n m : RZ) :
    exec (.udiv d n m) s = some (s.w d (if s.r m = 0 then 0 else s.r n / s.r m)) := by rw [exec]; try rfl
@[simp] theorem exec_sdiv (d n m : RZ) :
    exec (.sdiv d n m) s =
      some (s.w d (if s.r m = 0 then 0 else BitVec.ofInt 32 ((s.r n).toInt.tdiv (s.r m).toInt))) := by rw [exec]; try rfl
@[simp] theorem exec_clz (d n : RZ) :
    exec (.clz d n) s = some (s.w d (if s.r n = 0 then 32 else BitVec.ofNat 32 (31 - Nat.log2 (s.r n).toNat))) := by rw [exec]; try rfl
@[simp] theorem exec_rev (d n : RZ) : exec (.rev d n) s = some (s.w d (bswap32 (s.r n))) := by rw [exec]; try rfl
@[simp] theorem exec_ldrG (sz : Size) (d a : Reg) :
    exec (.ldrG sz d a) s = some (s.w (.reg d) (loadLE sz s.mem (s.r (.reg a)))) := by rw [exec]; try rfl
@[simp] theorem exec_strG (sz : Size) (src : RZ) (a : Reg) :
    exec (.strG sz src a) s = some (setMem s (storeLE sz s.mem (s.r (.reg a)) (s.r src))) := by rw [exec]; try rfl
@[simp] theorem exec_ldrC (d : Reg) (k : Fin 2048) : exec (.ldrC d k) s = some (s.w (.reg d) (s.ctx k)) := by rw [exec]; try rfl
@[simp] theorem exec_strC (src : RZ) (k : Fin 2048) : exec (.strC src k) s = some (setCtx s k (s.r src)) := by rw [exec]; try rfl

end ExecLemmas

@[simp] theorem setCtx_ctx_r (s : State) (m : Mem) (d : RZ) : ({ s with mem := m } : State).r d = s.r d := by
  cases d <;> rfl
@[simp] theorem mem_ctx (s : State) (m : Mem) : ({ s with mem := m } : State).ctx = s.ctx := by cases s <;> rfl
@[simp] theorem mem_mem (s : State) (m : Mem) : ({ s with mem := m } : State).mem = m := by cases s <;> rfl

@[simp] theorem execAll_movi (d : Reg) (v : W) (s : State) : execAll (movi d v) s = s.w (.reg d) v := by
  simp only [movi, execAll_cons, execAll_nil, exec_movz, exec_movk, Option.getD_some, r_w_same, w_w]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

/-! ## Condition register compares -/

theorem toPpc_ext {t u : State} (h1 : t.ctx = u.ctx) (h2 : t.mem = u.mem) : toPpc t = toPpc u := by
  simp only [toPpc, h1, h2]

theorem sub_gt_s (a b : W) :
    (!(addWithCarry a (~~~b) true).2.2.1 &&
      ((addWithCarry a (~~~b) true).2.1 == (addWithCarry a (~~~b) true).2.2.2.2)) = b.slt a := by
  have h1 := sub_n_ne_v a b
  have h2 := sub_z a b
  revert h1 h2
  generalize (addWithCarry a (~~~b) true).2.1 = n
  generalize (addWithCarry a (~~~b) true).2.2.1 = z
  generalize (addWithCarry a (~~~b) true).2.2.2.2 = v
  intro h1 h2; subst h2
  have e : (n == v) = !(n != v) := by cases n <;> cases v <;> rfl
  rw [e, h1]
  have := @BitVec.toInt_inj 32 a b
  simp only [BitVec.slt]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : a.toInt < b.toInt <;> by_cases h3 : b.toInt < a.toInt <;> simp [h1, h2, h3] <;> first | omega | exact h1 (this.mp (by omega))

theorem sub_gt_u (a b : W) :
    ((addWithCarry a (~~~b) true).2.2.2.1 && !(addWithCarry a (~~~b) true).2.2.1) = b.ult a := by
  rw [sub_c, sub_z]
  have := @BitVec.toNat_inj 32 a b
  simp only [BitVec.ult]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : a.toNat < b.toNat <;> by_cases h3 : b.toNat < a.toNat <;> simp [h1, h2, h3] <;> first | omega | exact h1 (this.mp (by omega))

/-- The CR value a compare of `A` and `B` into field `f` produces. -/
def cmpCr (t : Ppc.State) (f : Nat) (sg : Bool) (A B : W) : W :=
  Ppc.setCrField t.cr f (Ppc.crValue (if sg then A.slt B else A.ult B) (if sg then B.slt A else B.ult A)
    (decide (A = B)) t.so)

theorem crTail_ctx (f : Nat) (sg : Bool) (s : State) :
    (execAll (crTail f sg) s).ctx = (setCtx s slotCR (Ppc.setCrField (toPpc s).cr f
      (Ppc.crValue ((if sg then Cond.lt else Cond.lo).holds s) ((if sg then Cond.gt else Cond.hi).holds s)
        s.z (toPpc s).so))).ctx := by
  cases sg <;> simp [crTail, lsl0, Ppc.setCrField, Ppc.crValue, Ppc.State.so]

theorem crTail_mem (f : Nat) (sg : Bool) (s : State) : (execAll (crTail f sg) s).mem = s.mem := by
  cases sg <;> simp [crTail, lsl0]

@[simp] theorem crCompare_ctx (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    (execAll (crCompare f sg a b) s).ctx = (setCtx s slotCR (cmpCr (toPpc s) f sg (s.r (.reg a)) (s.r b))).ctx := by
  simp only [crCompare, execAll_cons, exec_subReg, Option.getD_some, if_true, w_zr, AShift.toShift,
    Shift.apply, Fin.val_zero, BitVec.shiftLeft_zero]
  rw [crTail_ctx]
  simp only [toPpc_flags, flags_z, cmpCr]
  cases sg <;> simp only [Cond.holds, flags_n, flags_z, flags_c, flags_v, Bool.false_eq_true, if_false, if_true]
  · rw [sub_gt_u, sub_c, sub_z, Bool.not_not]; rfl
  · rw [sub_gt_s, sub_n_ne_v, sub_z]; rfl

@[simp] theorem crCompare_mem (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    (execAll (crCompare f sg a b) s).mem = s.mem := by
  simp only [crCompare, execAll_cons, exec_subReg, Option.getD_some, if_true, w_zr]
  rw [crTail_mem]; rfl

@[simp] theorem toPpc_crCompare (f : Nat) (sg : Bool) (a : Reg) (b : RZ) (s : State) :
    toPpc (execAll (crCompare f sg a b) s) = { toPpc s with cr := cmpCr (toPpc s) f sg (s.r (.reg a)) (s.r b) } := by
  rw [← toPpc_setCtx_cr]; exact toPpc_ext (crCompare_ctx ..) (crCompare_mem ..)

@[simp] theorem cmpSigned_eq (t : Ppc.State) (f : Nat) (a b : W) :
    Ppc.cmpSigned t f a b = { t with cr := cmpCr t f true a b } := by cases t <;> rfl
@[simp] theorem cmpUnsigned_eq (t : Ppc.State) (f : Nat) (a b : W) :
    Ppc.cmpUnsigned t f a b = { t with cr := cmpCr t f false a b } := by cases t <;> rfl
@[simp] theorem cr0_eq (t : Ppc.State) (r : W) : Ppc.cr0 t r = { t with cr := cmpCr t 0 true r 0 } := by cases t <;> rfl

/-! ## Branches -/

@[simp] theorem cmp0_z (a : W) : (addWithCarry a 4294967295#32 true).2.2.1 = decide (a = 0) := by
  have := sub_z a 0; simpa using this

@[simp] theorem and_bit_eq_zero' (v : W) (k : Nat) :
    decide ((v &&& (1#32 <<< k)) = 0#32) = !v.getLsbD k := by
  by_cases hk : k < 32
  · exact and_bit_eq_zero v k hk
  · have : (1#32 <<< k) = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; omega
    rw [this, BitVec.getLsbD_of_ge v k (by omega)]; simp

@[simp] theorem branch_ok (bo bi : Nat) (lk : Bool) (t : State) :
    toPpc (execAll (branch bo bi lk) t) =
      let r := Ppc.branchCond (toPpc t) bo bi
      let s' := if lk then { r.1 with lr := t.r (.reg x3) + 4 } else r.1
      { s' with pc := if r.2 then t.r (.reg x6) else t.r (.reg x3) + 4 } := by
  by_cases h4 : bo &&& 4 = 0 <;> by_cases h16 : bo &&& 16 = 0 <;> by_cases h8 : bo &&& 8 = 0 <;>
    by_cases h2 : bo &&& 2 = 0 <;> cases lk <;>
    by_cases hc : (toPpc t).ctr - 1#32 = 0#32 <;> by_cases hb : (toPpc t).cr.getLsbD (31 - bi) <;>
    simp [branch, Ppc.branchCond, lsl0, h4, h16, h8, h2, Ppc.crBit, hc, hb]

@[simp] theorem branchCond_pc (t : Ppc.State) (bo bi : Nat) : (Ppc.branchCond t bo bi).1.pc = t.pc := by
  simp only [Ppc.branchCond]; split <;> rfl

/-! ## Condition register logic on 0/1 values -/

def b2w (b : Bool) : W := if b then 1 else 0

@[simp] theorem shr_and_one' (v : W) (k : Nat) : (v >>> (31 - k)) &&& 1#32 = b2w (v.getLsbD (31 - k)) := by
  have := shr_and_one v (31 - k) (by omega)
  simp only [b2w]; exact this
@[simp] theorem sub31_mod (k : Nat) : (31 - k) % 32 = 31 - k := Nat.mod_eq_of_lt (by omega)
@[simp] theorem b2w_and (a b : Bool) : b2w a &&& b2w b = b2w (a && b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_or (a b : Bool) : b2w a ||| b2w b = b2w (a || b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_xor (a b : Bool) : b2w a ^^^ b2w b = b2w (a ^^ b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_xor1 (a : Bool) : b2w a ^^^ 1#32 = b2w (!a) := by cases a <;> rfl
@[simp] theorem b2w_bic (a b : Bool) : b2w a &&& ~~~b2w b = b2w (a && !b) := by cases a <;> cases b <;> rfl
@[simp] theorem b2w_eq0 (a : Bool) : decide (b2w a = 0#32) = !a := by cases a <;> rfl

/-! ## Rotates -/

theorem fld_lt (w : W) (a b : Nat) : fld w a b < 2 ^ (b - a + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rotr_sub (v : W) (sh : Nat) (h : sh < 32) : v.rotateRight (32 - sh) = v.rotateLeft sh := by
  have := rotr_eq_rotl v sh h
  by_cases h0 : sh = 0
  · subst h0
    rw [← BitVec.rotateRight_mod_eq_rotateRight]; simpa using this
  · rwa [Nat.mod_eq_of_lt (by omega)] at this

@[simp] theorem rotr_fld (v : W) (w : W) : v.rotateRight (32 - fld w 16 20) = v.rotateLeft (fld w 16 20) :=
  rotr_sub v _ (fld_lt w 16 20)

/-! ## Multiply high -/

@[simp] theorem mulhwu' (a b : W) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (a.toNat * b.toNat) >>> 32) = BitVec.ofNat 32 (a.toNat * b.toNat / 4294967296) :=
  mulhwu_eq a b
@[simp] theorem high32' (x : Int) :
    BitVec.setWidth 32 (BitVec.ofInt 64 x >>> 32) = (BitVec.ofInt 64 x).extractLsb' 32 32 := high32 _

@[simp] theorem sshr31 (a : W) : a.sshiftRight 31 = if a.msb then BitVec.allOnes 32 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a.getLsbD 31 <;> simp


theorem fld_22_30 (w : W) : fld w 22 30 = fld w 21 30 % 512 := by
  simp only [fld, Nat.shiftRight_eq_div_pow]; omega
theorem fld_21_21 (w : W) : fld w 21 21 = fld w 21 30 / 512 := by
  simp only [fld, Nat.shiftRight_eq_div_pow]; omega

/-! ## Shifts -/

@[simp] theorem and32_eq_zero (x : W) : (x &&& 32#32 = 0#32) = (x[5] = false) := by
  apply propext; constructor
  · intro h; have := congrArg (fun v => v.getLsbD 5) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [h]

theorem fld_16_20_lt (w : W) : fld w 16 20 < 32 := fld_lt w 16 20
@[simp] theorem fld_16_20_mod (w : W) : fld w 16 20 % 32 = fld w 16 20 := Nat.mod_eq_of_lt (fld_16_20_lt w)
@[simp] theorem fld_16_20_ge (w : W) : (32 ≤ fld w 16 20) = False := by
  have := fld_16_20_lt w; simp; omega
theorem and_mask_eq_zero (x : W) (n : Nat) (hn : n < 32) :
    (x &&& BitVec.ofNat 32 (2 ^ n - 1) = 0#32) = (x.toNat % 2 ^ n = 0) := by
  apply propext
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  simp
@[simp] theorem ca_set (x : W) : x &&& 3758096383#32 ||| 536870912#32 = x ||| 536870912#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

end Proof
