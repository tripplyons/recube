import Proof.Psq.StoreElem

/-! `psq_st` body: one lemma per defined quantization type. -/
namespace Proof
open Spec Arm Impl Lemmas

theorem storeBody0 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 0#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 0#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 0 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13⟩ := setupS0 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF0 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) e0
  have b0 := qputV0 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 4#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF0 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 4#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) f0
    have c0 := qputV0 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 4#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody4 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 4#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 4#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 4 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS4 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF4 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV4 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 1#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF4 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV4 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody5 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 5#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 5#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 5 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS5 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF5 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV5 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 2#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF5 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV5 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody6 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 6#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 6#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 6 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS6 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF6 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV6 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 1#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF6 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV6 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 1#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

theorem storeBody7 (w : W) (t : State) (g ea : W) (h1 : t.r (.reg x1) = ea) (h7 : t.r (.reg x7) = g)
    (h9 : t.r (.reg x9) = 7#32) (hg : Ppc.gqr (toPpc t) (fld w 17 19) = g)
    (hr : isRam ea = true) (hn : (g &&& 7#32) = 7#32) :
    toPpc (execAll (psqStoreBody w) t) =
      Ppc.psqStore (toPpc t) (rD w) (rA w) (fld w 0 5 % 2 = 1) ea (fld w 16 16 = 1) (fld w 17 19) := by
  have hn' : (g &&& (7 : W)) = 7 := hn
  obtain ⟨a0, a1, a9, a10, a11, a12, a13, a14, a15⟩ := setupS7 t g h7 h9
  unfold psqStoreBody
  simp only [execAll_append]
  generalize execAll (psqSetup false) t = s1 at a0 a1 a9 a10 a11 a12 a13 a14 a15
  have e0 : (execAll [ldF 0 (rD w)] s1).d 0 = (toPpc t).ps0 (rD w) := by simp [ldF, a0]
  have e1 : toPpc (execAll [ldF 0 (rD w)] s1) = toPpc t := by simp [ldF, a0]
  obtain ⟨b1, b9, b10, b11, b13, b14, b15⟩ := qputF7 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  have b0 := qputV7 (execAll [ldF 0 (rD w)] s1) ea _ (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [ldF, a1, h1])
    (by simp [ldF, a9]) (by simp [ldF, a10]) (by simp [ldF, a11]) (by simp [ldF, a14]) (by simp [ldF, a15]) e0
  rw [e1] at b0
  have b13' : (execAll qput (execAll [ldF 0 (rD w)] s1)).r (.reg x13) = 2#32 := by rw [b13]; simp [ldF, a13]
  generalize execAll qput (execAll [ldF 0 (rD w)] s1) = s2 at b0 b1 b9 b10 b11 b13' b14 b15
  unfold Ppc.psqStore
  simp only [hr, hg, hn', Bool.not_true]
  by_cases hwb : fld w 16 16 = 1
  · simp only [hwb, if_true]
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, b0, b1, Ppc.State.setGpr]
  · simp only [hwb, if_false, execAll_append]
    have f0 : (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2).d 0 = (toPpc t).ps1 (rD w) := by
      simp [b0]
    have f1 : toPpc (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) = toPpc s2 := by simp
    obtain ⟨c1, -, -, -, c13, -, -⟩ := qputF7 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    have c0 := qputV7 (execAll [Instr.fldrC 0 (ps1K (rD w)), Instr.addReg false (RZ.reg x1) (RZ.reg x1) (RZ.reg x13) AShift.lsl 0] s2) (ea + 2#32) _
      (Fp.scaleOf (g >>> 8 &&& 63#32).toNat) (by simp [b1, b13']) (by simp [b9]) (by simp [b10]) (by simp [b11]) (by simp [b14, ldF, a14]) (by simp [b15, ldF, a15]) f0
    rw [f1, b0] at c0
    generalize execAll qput _ = s4 at c0 c1 c13
    by_cases hu : fld w 0 5 % 2 = 1 <;>
    simp [psqTail, stg, advance, Ppc.State.next, Ppc.qsize, rD, rA, hu, c0, c1, c13, b13', awc_cancel,
      Ppc.State.setGpr]

end Proof
