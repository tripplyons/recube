import Spec.Ppc.Basic

/-! Gekko floating point: opcodes 59 and 63, floating-point loads and stores, and
paired singles (opcode 4 and the quantized `psq` loads and stores). -/
namespace Spec.Ppc
open Spec.Fp (D)

/-- Record form of floating-point instructions: CR1 gets FPSCR bits FX, FEX, VX, OX. -/
def cr1 (s : State) : State := { s with cr := setCrField s.cr 1 (s.fpscr >>> 28) }

/-- The CR field value for a floating-point comparison: FL FG FE FU. -/
def fpcc : Fp.Cmp → W
  | .lt => 8 | .gt => 4 | .eq => 2 | .un => 1

/-- `fsel`: `c` if `a ≥ 0` (including -0), else `b`; a NaN `a` selects `b`. -/
def fsel (a b c : D) : D :=
  match Fp.cmp a Fp.zero with
  | .gt | .eq => c
  | _ => b

/-- Negate unless NaN (`fnmadd`, `fnmsub`). -/
def negNum (x : D) : D := if Fp.isNaN x then x else Fp.neg x

/-- `fctiw`, `fctiwz`: the integer in the low word; the high word is 0xFFF80000, with
bit 32 set when the result is 0 and the operand is negative. -/
def ctiw (b : D) (i : W) : D :=
  let i : W := if Fp.isNaN b then 0x80000000 else i
  (if i = 0 ∧ b.msb then (0xFFF80001 : W) else 0xFFF80000) ++ i

/-- Floating-point loads and stores. `kind`: 0 single load, 1 double load, 2 single
store, 3 double store, 4 `stfiwx`. -/
def fpMem (s : State) (kind : Nat) (upd : Bool) (d a : Fin 32) (ea : W) : State :=
  if !isRam ea then s.external else
  let m := s.mem
  let s' := match kind with
    | 0 => let v := Fp.loadS (Mem.read32 m ea); s.setPs d v v
    | 1 => s.setPs0 d (Mem.read64 m ea)
    | 2 => { s with mem := Mem.write32 m ea (Fp.storeS (s.ps0 d)) }
    | 3 => { s with mem := Mem.write64 m ea (s.ps0 d) }
    | _ => { s with mem := Mem.write32 m ea ((s.ps0 d).extractLsb' 0 32) }
  (if upd then s'.setGpr a ea else s').next

/-- Single-precision arithmetic, primary opcode 59. Results fill both slots. -/
def fp59 (w : W) (s : State) : State :=
  let d := reg (fld w 6 10)
  let A := s.ps0 (reg (fld w 11 15))
  let B := s.ps0 (reg (fld w 16 20))
  let C := s.ps0 (reg (fld w 21 25))
  let r : Option D := match fld w 26 30 with
    | 18 => some (Fp.roundS (Fp.div A B))
    | 20 => some (Fp.roundS (Fp.sub A B))
    | 21 => some (Fp.roundS (Fp.add A B))
    | 24 => some (Fp.roundS (Fp.div Fp.one B))
    | 25 => some (Fp.roundS (Fp.mul A C))
    | 28 => some (Fp.roundS (Fp.fma A C (Fp.neg B)))
    | 29 => some (Fp.roundS (Fp.fma A C B))
    | 30 => some (negNum (Fp.roundS (Fp.fma A C (Fp.neg B))))
    | 31 => some (negNum (Fp.roundS (Fp.fma A C B)))
    | _ => none
  match r with
  | none => s.fault
  | some r =>
    let s' := s.setPs d r r
    (if fld w 31 31 = 1 then cr1 s' else s').next

/-- Double-precision arithmetic and FPSCR moves, primary opcode 63. Results go to
slot 0 only, except `frsp`, which fills both. -/
def fp63 (w : W) (s : State) : State :=
  let d := reg (fld w 6 10)
  let A := s.ps0 (reg (fld w 11 15))
  let B := s.ps0 (reg (fld w 16 20))
  let C := s.ps0 (reg (fld w 21 25))
  let rc := fun (s : State) => (if fld w 31 31 = 1 then cr1 s else s).next
  let arith : Option D := match fld w 26 30 with
    | 18 => some (Fp.div A B)
    | 20 => some (Fp.sub A B)
    | 21 => some (Fp.add A B)
    | 23 => some (fsel A B C)
    | 25 => some (Fp.mul A C)
    | 26 => some (Fp.div Fp.one (Fp.sqrt B))
    | 28 => some (Fp.fma A C (Fp.neg B))
    | 29 => some (Fp.fma A C B)
    | 30 => some (negNum (Fp.fma A C (Fp.neg B)))
    | 31 => some (negNum (Fp.fma A C B))
    | _ => none
  match arith with
  | some r => rc (s.setPs0 d r)
  | none =>
  match fld w 21 30 with
  | 0 | 32 => ({ s with cr := setCrField s.cr (fld w 6 8) (fpcc (Fp.cmp A B)) }).next -- fcmpu, fcmpo
  | 12 => let r := Fp.roundS B; rc (s.setPs d r r)                             -- frsp
  | 14 => rc (s.setPs0 d (ctiw B (Fp.cvtns B)))                                 -- fctiw
  | 15 => rc (s.setPs0 d (ctiw B (Fp.cvtzs B)))                                 -- fctiwz
  | 40 => rc (s.setPs0 d (Fp.neg B))                                            -- fneg
  | 72 => rc (s.setPs0 d B)                                                     -- fmr
  | 136 => rc (s.setPs0 d (Fp.nabs B))                                          -- fnabs
  | 264 => rc (s.setPs0 d (Fp.abs B))                                           -- fabs
  | 583 => rc (s.setPs0 d ((0xFFF80000 : W) ++ s.fpscr))                        -- mffs
  | 711 =>                                                                      -- mtfsf
    let fm := fld w 7 14
    let m : W := (List.range 8).foldl (fun m f =>
      if fm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0
    rc { s with fpscr := (s.fpscr &&& ~~~m) ||| (B.extractLsb' 0 32 &&& m) }
  | 134 => rc { s with fpscr := setCrField s.fpscr (fld w 6 8) (BitVec.ofNat 32 (fld w 16 19)) } -- mtfsfi
  | 38 => rc { s with fpscr := setCrBit s.fpscr (fld w 6 10) true }             -- mtfsb1
  | 70 => rc { s with fpscr := setCrBit s.fpscr (fld w 6 10) false }            -- mtfsb0
  | _ => s.fault

/-- Graphics quantization register `i`. -/
def gqr (s : State) (i : Nat) : W := s.spr (Fin.ofNat 1024 (912 + i))

/-- Bytes per element of a quantization type; 0 for the undefined types 1-3. -/
def qsize (ty : Nat) : Nat :=
  match ty with
  | 0 => 4 | 4 | 6 => 1 | 5 | 7 => 2 | _ => 0

/-- Paired-single load (`psq_l` family) through GQR `i`. With `wbit`, slot 1 gets 1.0. -/
def psqLoad (s : State) (d a : Fin 32) (upd : Bool) (ea : W) (wbit : Bool) (i : Nat) : State :=
  if !isRam ea then s.external else
  let g := gqr s i
  let ty := ((g >>> 16) &&& 7).toNat
  let sc := Fp.scaleOf ((g >>> 24) &&& 0x3F).toNat
  let m := s.mem
  let get : W → D := fun x => match ty with
    | 4 => Fp.dequant ((Mem.read8 m x).setWidth 32) sc
    | 5 => Fp.dequant ((Mem.read16 m x).setWidth 32) sc
    | 6 => Fp.dequant ((Mem.read8 m x).signExtend 32) sc
    | 7 => Fp.dequant ((Mem.read16 m x).signExtend 32) sc
    | _ => Fp.loadS (Mem.read32 m x)
  if qsize ty = 0 then s.external else
  let s' := s.setPs d (get ea) (if wbit then Fp.one else get (ea + BitVec.ofNat 32 (qsize ty)))
  (if upd then s'.setGpr a ea else s').next

/-- Paired-single store (`psq_st` family) through GQR `i`. With `wbit`, only slot 0. -/
def psqStore (s : State) (d a : Fin 32) (upd : Bool) (ea : W) (wbit : Bool) (i : Nat) : State :=
  if !isRam ea then s.external else
  let g := gqr s i
  let ty := (g &&& 7).toNat
  let sc := Fp.scaleOf ((g >>> 8) &&& 0x3F).toNat
  let put : Mem → W → D → Mem := fun m x v => match ty with
    | 4 => Mem.write8 m x ((Fp.quant v sc 0 255).extractLsb' 0 8)
    | 5 => Mem.write16 m x ((Fp.quant v sc 0 65535).extractLsb' 0 16)
    | 6 => Mem.write8 m x ((Fp.quant v sc (-128) 127).extractLsb' 0 8)
    | 7 => Mem.write16 m x ((Fp.quant v sc (-32768) 32767).extractLsb' 0 16)
    | _ => Mem.write32 m x (Fp.storeS v)
  if qsize ty = 0 then s.external else
  let m := put s.mem ea (s.ps0 d)
  let m := if wbit then m else put m (ea + BitVec.ofNat 32 (qsize ty)) (s.ps1 d)
  let s' := { s with mem := m }
  (if upd then s'.setGpr a ea else s').next

/-- Paired singles, primary opcode 4. Arithmetic results are rounded to single
precision in each slot; moves, merges, negation and `ps_sel` are not rounded. -/
def paired (w : W) (s : State) : State :=
  let d := reg (fld w 6 10)
  let a := reg (fld w 11 15)
  let b := reg (fld w 16 20)
  let c := reg (fld w 21 25)
  let A0 := s.ps0 a
  let A1 := s.ps1 a
  let B0 := s.ps0 b
  let B1 := s.ps1 b
  let C0 := s.ps0 c
  let C1 := s.ps1 c
  let rs := Fp.roundS
  let both := fun (v0 v1 : D) =>
    let s' := s.setPs d v0 v1
    (if fld w 31 31 = 1 then cr1 s' else s').next
  match fld w 26 30 with
  | 10 => both (rs (Fp.add A0 B1)) (rs C1)                                      -- ps_sum0
  | 11 => both (rs C0) (rs (Fp.add A0 B1))                                      -- ps_sum1
  | 12 => both (rs (Fp.mul A0 C0)) (rs (Fp.mul A1 C0))                          -- ps_muls0
  | 13 => both (rs (Fp.mul A0 C1)) (rs (Fp.mul A1 C1))                          -- ps_muls1
  | 14 => both (rs (Fp.fma A0 C0 B0)) (rs (Fp.fma A1 C0 B1))                    -- ps_madds0
  | 15 => both (rs (Fp.fma A0 C1 B0)) (rs (Fp.fma A1 C1 B1))                    -- ps_madds1
  | 18 => both (rs (Fp.div A0 B0)) (rs (Fp.div A1 B1))                          -- ps_div
  | 20 => both (rs (Fp.sub A0 B0)) (rs (Fp.sub A1 B1))                          -- ps_sub
  | 21 => both (rs (Fp.add A0 B0)) (rs (Fp.add A1 B1))                          -- ps_add
  | 23 => both (fsel A0 B0 C0) (fsel A1 B1 C1)                                  -- ps_sel
  | 24 => both (rs (Fp.div Fp.one B0)) (rs (Fp.div Fp.one B1))                  -- ps_res
  | 25 => both (rs (Fp.mul A0 C0)) (rs (Fp.mul A1 C1))                          -- ps_mul
  | 26 => both (rs (Fp.div Fp.one (Fp.sqrt B0))) (rs (Fp.div Fp.one (Fp.sqrt B1))) -- ps_rsqrte
  | 28 => both (rs (Fp.fma A0 C0 (Fp.neg B0))) (rs (Fp.fma A1 C1 (Fp.neg B1)))  -- ps_msub
  | 29 => both (rs (Fp.fma A0 C0 B0)) (rs (Fp.fma A1 C1 B1))                    -- ps_madd
  | 30 => both (negNum (rs (Fp.fma A0 C0 (Fp.neg B0))))
               (negNum (rs (Fp.fma A1 C1 (Fp.neg B1))))                         -- ps_nmsub
  | 31 => both (negNum (rs (Fp.fma A0 C0 B0))) (negNum (rs (Fp.fma A1 C1 B1)))  -- ps_nmadd
  | _ =>
  match fld w 21 30 with
  | 0 | 32 => ({ s with cr := setCrField s.cr (fld w 6 8) (fpcc (Fp.cmp A0 B0)) }).next -- ps_cmpu0, ps_cmpo0
  | 64 | 96 => ({ s with cr := setCrField s.cr (fld w 6 8) (fpcc (Fp.cmp A1 B1)) }).next -- ps_cmpu1, ps_cmpo1
  | 40 => both (Fp.neg B0) (Fp.neg B1)                                          -- ps_neg
  | 72 => both B0 B1                                                            -- ps_mr
  | 136 => both (Fp.nabs B0) (Fp.nabs B1)                                       -- ps_nabs
  | 264 => both (Fp.abs B0) (Fp.abs B1)                                         -- ps_abs
  | 528 => both A0 B0                                                           -- ps_merge00
  | 560 => both A0 B1                                                           -- ps_merge01
  | 592 => both A1 B0                                                           -- ps_merge10
  | 624 => both A1 B1                                                           -- ps_merge11
  | 1014 => s.external                                                          -- dcbz_l
  | _ =>
  let ra0 : W := if fld w 11 15 = 0 then 0 else s.gpr a
  match fld w 25 30 with
  | 6 => psqLoad s d a false (ra0 + s.gpr b) (fld w 21 21 = 1) (fld w 22 24)    -- psq_lx
  | 38 => psqLoad s d a true (s.gpr a + s.gpr b) (fld w 21 21 = 1) (fld w 22 24) -- psq_lux
  | 7 => psqStore s d a false (ra0 + s.gpr b) (fld w 21 21 = 1) (fld w 22 24)   -- psq_stx
  | 39 => psqStore s d a true (s.gpr a + s.gpr b) (fld w 21 21 = 1) (fld w 22 24) -- psq_stux
  | _ => s.fault

end Spec.Ppc
