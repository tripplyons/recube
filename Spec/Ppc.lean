import Spec.Image
import Spec.Fp

/-! Pinned. Semantics of the modeled Gekko (PowerPC 750CL) instructions.

The status word is 0 while running, 1 after `sc`, 2 after a fault, and 3 when the
guest needs its environment: an access outside main RAM (see `isRam`), `mftb`, the
decrementer and time base SPRs, a DMA start through DMAL, `dcbz_l`, traps, and
paired-single quantization types 1-3, which the hardware leaves undefined. A status
3 stop leaves the PC on that instruction and changes nothing else, so an environment can
perform the instruction and resume. Once the status is nonzero, the machine stops.

Faults (status 2): undefined encodings, OE=1 (overflow-recording) forms, `lwarx`,
`stwcx.`, `mcrfs` and `mcrxr`.

Not modeled: exceptions and interrupts (`rfi` is modeled as a branch that restores
MSR), MSR bits (FP available, paired singles enable), address translation, and caches
(cache operations other than `dcbz` do nothing). Floating point follows `Spec.Fp`, with
the deviations listed there; the FPSCR changes only through `mtfsf`, `mtfsfi`, `mtfsb0`
and `mtfsb1`, and single-precision multiplies do not round frC to 25 bits. -/
namespace Spec.Ppc
open Spec.Fp (D)

structure State where
  gpr : Fin 32 → W
  /-- Floating-point registers: paired-single slot 0 (the FPR) and slot 1. -/
  ps0 : Fin 32 → D
  ps1 : Fin 32 → D
  cr : W
  xer : W
  lr : W
  ctr : W
  fpscr : W
  msr : W
  pc : W
  status : W
  /-- Segment registers. -/
  sr : Fin 16 → W
  /-- SPRs by number, except XER (1), LR (8) and CTR (9), which are the fields above. -/
  spr : Fin 1024 → W
  mem : Mem

namespace State
def setGpr (s : State) (i : Fin 32) (v : W) : State :=
  { s with gpr := fun j => if j = i then v else s.gpr j }
def setPs0 (s : State) (i : Fin 32) (v : D) : State :=
  { s with ps0 := fun j => if j = i then v else s.ps0 j }
def setPs (s : State) (i : Fin 32) (v0 v1 : D) : State :=
  { s with ps0 := fun j => if j = i then v0 else s.ps0 j,
           ps1 := fun j => if j = i then v1 else s.ps1 j }
def next (s : State) : State := { s with pc := s.pc + 4 }
def fault (s : State) : State := { s with status := 2 }
def external (s : State) : State := { s with status := 3 }
/-- XER[SO], XER[CA]. PowerPC bit i of a word is `BitVec` bit 31 - i. -/
def so (s : State) : Bool := s.xer.getLsbD 31
def ca (s : State) : Bool := s.xer.getLsbD 29
def setCa (s : State) (c : Bool) : State :=
  { s with xer := if c then s.xer ||| 0x20000000 else s.xer &&& ~~~0x20000000 }
end State

def reg (n : Nat) : Fin 32 := Fin.ofNat 32 n

/-- The 4-bit condition field value LT GT EQ SO, in the low bits of a word. -/
def crValue (lt gt eq so : Bool) : W :=
  (if lt then 8 else 0) ||| (if gt then 4 else 0) ||| (if eq then 2 else 0) ||| (if so then 1 else 0)

/-- Replace condition field `f` (0-7) of `cr` with the low 4 bits of `v`. -/
def setCrField (cr : W) (f : Nat) (v : W) : W :=
  let sh := 28 - 4 * f
  (cr &&& ~~~((0xF : W) <<< sh)) ||| ((v &&& 0xF) <<< sh)

def crBit (cr : W) (i : Nat) : Bool := cr.getLsbD (31 - i)
def setCrBit (cr : W) (i : Nat) (b : Bool) : W :=
  let m : W := (1 : W) <<< (31 - i)
  if b then cr ||| m else cr &&& ~~~m

def cmpSigned (s : State) (f : Nat) (a b : W) : State :=
  { s with cr := setCrField s.cr f (crValue (a.slt b) (b.slt a) (a = b) s.so) }
def cmpUnsigned (s : State) (f : Nat) (a b : W) : State :=
  { s with cr := setCrField s.cr f (crValue (a.ult b) (b.ult a) (a = b) s.so) }
/-- Record form: compare the result with zero into CR0. -/
def cr0 (s : State) (r : W) : State := cmpSigned s 0 r 0

/-- PowerPC MASK(mb, me): ones from bit mb to bit me, wrapping when mb > me. -/
def mask (mb me : Nat) : W :=
  let m1 : W := BitVec.allOnes 32 >>> mb
  let m2 : W := BitVec.allOnes 32 <<< (31 - me)
  if mb ≤ me then m1 &&& m2 else m1 ||| m2

/-- `a + b + c` and its carry out of bit 0. -/
def addCarry (a b : W) (c : Bool) : W × Bool :=
  let n := a.toNat + b.toNat + c.toNat
  (BitVec.ofNat 32 n, decide (2 ^ 32 ≤ n))

def clz32 (v : W) : W := if v = 0 then 32 else BitVec.ofNat 32 (31 - Nat.log2 v.toNat)
def simm (w : W) : W := (w.extractLsb' 0 16).signExtend 32
def uimm (w : W) : W := BitVec.ofNat 32 (fld w 16 31)

/-- Branch condition test shared by bc, bclr and bcctr. Returns the state with CTR
updated and whether the branch is taken. -/
def branchCond (s : State) (bo bi : Nat) : State × Bool :=
  let s := if bo &&& 4 = 0 then { s with ctr := s.ctr - 1 } else s
  let ctrOk := bo &&& 4 ≠ 0 || ((s.ctr ≠ 0) != (bo &&& 2 ≠ 0))
  let condOk := bo &&& 16 ≠ 0 || (crBit s.cr bi == (bo &&& 8 ≠ 0))
  (s, ctrOk && condOk)

/-- XO-form arithmetic (primary opcode 31, 9-bit extended opcode). Returns the result
and the new XER[CA] when the instruction sets it. -/
def arith (xo : Nat) (a b : W) (ca : Bool) : Option (W × Option Bool) :=
  let withCa := fun (p : W × Bool) => some (p.1, some p.2)
  match xo with
  | 8 => withCa (addCarry (~~~a) b true)                       -- subfc
  | 10 => withCa (addCarry a b false)                          -- addc
  | 11 => some (BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32), none) -- mulhwu
  | 40 => some (b - a, none)                                   -- subf
  | 75 => some ((BitVec.ofInt 64 (a.toInt * b.toInt)).extractLsb' 32 32, none) -- mulhw
  | 104 => some (-a, none)                                     -- neg
  | 136 => withCa (addCarry (~~~a) b ca)                       -- subfe
  | 138 => withCa (addCarry a b ca)                            -- adde
  | 200 => withCa (addCarry (~~~a) 0 ca)                       -- subfze
  | 202 => withCa (addCarry a 0 ca)                            -- addze
  | 232 => withCa (addCarry (~~~a) (BitVec.allOnes 32) ca)     -- subfme
  | 234 => withCa (addCarry a (BitVec.allOnes 32) ca)          -- addme
  | 235 => some (a * b, none)                                  -- mullw
  | 266 => some (a + b, none)                                  -- add
  | 459 => some (if b = 0 then 0 else a / b, none)             -- divwu
  | 491 =>                                                     -- divw
    if b = 0 ∨ (a = 0x80000000 ∧ b = BitVec.allOnes 32) then
      some (if a.msb then BitVec.allOnes 32 else 0, none)
    else some (BitVec.ofInt 32 (a.toInt.tdiv b.toInt), none)
  | _ => none

/-- X-form logical, shift and extend instructions writing rA from rS and rB.
Returns the result and the new XER[CA] for the algebraic shifts. -/
def logical (xo : Nat) (w rs rb : W) : Option (W × Option Bool) :=
  let sraw := fun (n : Nat) =>
    if 32 ≤ n then some (if rs.msb then BitVec.allOnes 32 else 0, some rs.msb)
    else some (rs.sshiftRight n, some (rs.msb && rs.toNat % 2 ^ n ≠ 0))
  match xo with
  | 24 => some (if rb.getLsbD 5 then 0 else rs <<< (rb.toNat % 32), none)   -- slw
  | 536 => some (if rb.getLsbD 5 then 0 else rs >>> (rb.toNat % 32), none)  -- srw
  | 792 => sraw (rb.toNat % 64)                                              -- sraw
  | 824 => sraw (fld w 16 20)                                                -- srawi
  | 26 => some (clz32 rs, none)                                              -- cntlzw
  | 28 => some (rs &&& rb, none)                                             -- and
  | 60 => some (rs &&& ~~~rb, none)                                          -- andc
  | 124 => some (~~~(rs ||| rb), none)                                       -- nor
  | 284 => some (~~~(rs ^^^ rb), none)                                       -- eqv
  | 316 => some (rs ^^^ rb, none)                                            -- xor
  | 412 => some (rs ||| ~~~rb, none)                                         -- orc
  | 444 => some (rs ||| rb, none)                                            -- or
  | 476 => some (~~~(rs &&& rb), none)                                       -- nand
  | 922 => some ((rs.extractLsb' 0 16).signExtend 32, none)                  -- extsh
  | 954 => some ((rs.extractLsb' 0 8).signExtend 32, none)                   -- extsb
  | _ => none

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

/-- Execute the instruction word `w` at `s.pc`. -/
def exec (w : W) (s : State) : State :=
  let op := fld w 0 5
  let d := reg (fld w 6 10)
  let a := reg (fld w 11 15)
  let b := reg (fld w 16 20)
  let rc := fld w 31 31 = 1
  let rA := s.gpr a
  let rB := s.gpr b
  let rS := s.gpr d
  let ra0 : W := if fld w 11 15 = 0 then 0 else rA
  let si := simm w
  let ui := uimm w
  let rec0 := fun (s : State) (r : W) => if rc then cr0 s r else s
  match op with
  | 3 => s.external                                                          -- twi
  | 4 => paired w s
  | 7 => (s.setGpr d (rA * si)).next                                         -- mulli
  | 8 => let r := addCarry (~~~rA) si true; ((s.setGpr d r.1).setCa r.2).next -- subfic
  | 10 => if fld w 10 10 = 1 then s.fault else (cmpUnsigned s (fld w 6 8) rA ui).next -- cmpli
  | 11 => if fld w 10 10 = 1 then s.fault else (cmpSigned s (fld w 6 8) rA si).next   -- cmpi
  | 12 => let r := addCarry rA si false; ((s.setGpr d r.1).setCa r.2).next   -- addic
  | 13 => let r := addCarry rA si false; (cr0 ((s.setGpr d r.1).setCa r.2) r.1).next -- addic.
  | 14 => (s.setGpr d (ra0 + si)).next                                       -- addi
  | 15 => (s.setGpr d (ra0 + (si <<< 16))).next                              -- addis
  | 16 =>                                                                    -- bc
    let (s', taken) := branchCond s (fld w 6 10) (fld w 11 15)
    let bd : W := (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32
    let s' := if rc then { s' with lr := s.pc + 4 } else s'
    if taken then { s' with pc := (if fld w 30 30 = 1 then 0 else s.pc) + bd } else s'.next
  | 17 => { s.next with status := 1 }                                        -- sc
  | 18 =>                                                                    -- b
    let li : W := (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32
    let s' := if rc then { s with lr := s.pc + 4 } else s
    { s' with pc := (if fld w 30 30 = 1 then 0 else s.pc) + li }
  | 19 =>
    let xo := fld w 21 30
    let cd := fld w 6 10
    let ca := crBit s.cr (fld w 11 15)
    let cb := crBit s.cr (fld w 16 20)
    let setBit := fun (v : Bool) => ({ s with cr := setCrBit s.cr cd v }).next
    match xo with
    | 0 =>                                                                   -- mcrf
      let v := (s.cr >>> (28 - 4 * fld w 11 13)) &&& 0xF
      ({ s with cr := setCrField s.cr (fld w 6 8) v }).next
    | 16 | 528 =>                                                            -- bclr, bcctr
      if xo = 528 ∧ fld w 6 10 &&& 4 = 0 then s.fault else
      let target := (if xo = 16 then s.lr else s.ctr) &&& ~~~3
      let (s', taken) := branchCond s (fld w 6 10) (fld w 11 15)
      let s' := if rc then { s' with lr := s.pc + 4 } else s'
      if taken then { s' with pc := target } else s'.next
    | 33 => setBit (!(ca || cb))                                             -- crnor
    | 50 =>                                                                  -- rfi
      let m : W := 0x87C0FF73
      { s with msr := ((s.msr &&& ~~~m) ||| (s.spr 27 &&& m)) &&& ~~~0x00040000,
               pc := s.spr 26 &&& ~~~3 }
    | 129 => setBit (ca && !cb)                                              -- crandc
    | 150 => s.next                                                          -- isync
    | 193 => setBit (ca != cb)                                               -- crxor
    | 225 => setBit (!(ca && cb))                                            -- crnand
    | 257 => setBit (ca && cb)                                               -- crand
    | 289 => setBit (ca == cb)                                               -- creqv
    | 417 => setBit (ca || !cb)                                              -- crorc
    | 449 => setBit (ca || cb)                                               -- cror
    | _ => s.fault
  | 20 =>                                                                    -- rlwimi
    let m := mask (fld w 21 25) (fld w 26 30)
    let r := (rS.rotateLeft (fld w 16 20) &&& m) ||| (rA &&& ~~~m)
    (rec0 (s.setGpr a r) r).next
  | 21 =>                                                                    -- rlwinm
    let r := rS.rotateLeft (fld w 16 20) &&& mask (fld w 21 25) (fld w 26 30)
    (rec0 (s.setGpr a r) r).next
  | 23 =>                                                                    -- rlwnm
    let r := rS.rotateLeft (rB.toNat % 32) &&& mask (fld w 21 25) (fld w 26 30)
    (rec0 (s.setGpr a r) r).next
  | 24 => (s.setGpr a (rS ||| ui)).next                                      -- ori
  | 25 => (s.setGpr a (rS ||| (ui <<< 16))).next                             -- oris
  | 26 => (s.setGpr a (rS ^^^ ui)).next                                      -- xori
  | 27 => (s.setGpr a (rS ^^^ (ui <<< 16))).next                             -- xoris
  | 28 => let r := rS &&& ui; (cr0 (s.setGpr a r) r).next                    -- andi.
  | 29 => let r := rS &&& (ui <<< 16); (cr0 (s.setGpr a r) r).next           -- andis.
  | 31 =>
    let xo9 := fld w 22 30
    let xo := fld w 21 30
    match arith xo9 rA rB s.ca with
    | some (r, c) =>
      if fld w 21 21 = 1 then s.fault else
      let s' := s.setGpr d r
      let s' := match c with | some c => s'.setCa c | none => s'
      (rec0 s' r).next
    | none =>
    match logical xo w rS rB with
    | some (r, c) =>
      let s' := s.setGpr a r
      let s' := match c with | some c => s'.setCa c | none => s'
      (rec0 s' r).next
    | none =>
    match xo with
    | 0 => if fld w 10 10 = 1 then s.fault else (cmpSigned s (fld w 6 8) rA rB).next     -- cmp
    | 32 => if fld w 10 10 = 1 then s.fault else (cmpUnsigned s (fld w 6 8) rA rB).next  -- cmpl
    | 4 => s.external                                                        -- tw
    | 19 => (s.setGpr d s.cr).next                                           -- mfcr
    | 83 => (s.setGpr d s.msr).next                                          -- mfmsr
    | 144 =>                                                                 -- mtcrf
      let crm := fld w 12 19
      let m : W := (List.range 8).foldl (fun m f =>
        if crm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0
      ({ s with cr := (s.cr &&& ~~~m) ||| (rS &&& m) }).next
    | 146 => ({ s with msr := rS }).next                                     -- mtmsr
    | 210 => ({ s with sr := fun i => if i.val = fld w 12 15 then rS else s.sr i }).next   -- mtsr
    | 242 => ({ s with sr := fun i => if i.val = (rB >>> 28).toNat then rS else s.sr i }).next -- mtsrin
    | 595 => (s.setGpr d (s.sr (Fin.ofNat 16 (fld w 12 15)))).next          -- mfsr
    | 659 => (s.setGpr d (s.sr (Fin.ofNat 16 (rB >>> 28).toNat))).next      -- mfsrin
    | 339 | 467 =>                                                           -- mfspr, mtspr
      let spr := fld w 16 20 * 32 + fld w 11 15
      if xo = 339 then
        match spr with
        | 1 => (s.setGpr d s.xer).next
        | 8 => (s.setGpr d s.lr).next
        | 9 => (s.setGpr d s.ctr).next
        | 22 | 268 | 269 => s.external                                       -- DEC, TBL, TBU
        | k => (s.setGpr d (s.spr (Fin.ofNat 1024 k))).next
      else
        match spr with
        | 1 => ({ s with xer := rS }).next
        | 8 => ({ s with lr := rS }).next
        | 9 => ({ s with ctr := rS }).next
        | 22 | 284 | 285 | 923 => s.external                                 -- DEC, TBL, TBU, DMAL
        | k => ({ s with spr := fun i => if i.val = k then rS else s.spr i }).next
    | 371 => s.external                                                      -- mftb
    | 54 | 86 | 246 | 278 | 306 | 470 | 566 | 982 => s.next                  -- cache, TLB ops
    | 1014 =>                                                                -- dcbz
      let ea := (ra0 + rB) &&& ~~~31
      if !isRam ea then s.external else
      ({ s with mem := fun x => if (x - ea).toNat < 32 then 0 else s.mem x }).next
    | 598 | 854 => s.next                                                    -- sync, eieio
    | 23 | 55 | 87 | 119 | 279 | 311 | 343 | 375 | 534 | 790 =>              -- indexed loads
      let upd := xo = 55 ∨ xo = 119 ∨ xo = 311 ∨ xo = 375
      let ea := (if upd then rA else ra0) + rB
      if !isRam ea then s.external else
      let m := s.mem
      let v : W :=
        if xo = 23 ∨ xo = 55 then Mem.read32 m ea
        else if xo = 87 ∨ xo = 119 then (Mem.read8 m ea).setWidth 32
        else if xo = 279 ∨ xo = 311 then (Mem.read16 m ea).setWidth 32
        else if xo = 343 ∨ xo = 375 then (Mem.read16 m ea).signExtend 32
        else if xo = 534 then bswap32 (Mem.read32 m ea)
        else (m (ea + 1) ++ m ea).setWidth 32
      let s' := s.setGpr d v
      (if upd then s'.setGpr a ea else s').next
    | 151 | 183 | 215 | 247 | 407 | 439 | 662 | 918 =>                      -- indexed stores
      let upd := xo = 183 ∨ xo = 247 ∨ xo = 439
      let ea := (if upd then rA else ra0) + rB
      if !isRam ea then s.external else
      let m := s.mem
      let m' :=
        if xo = 151 ∨ xo = 183 then Mem.write32 m ea rS
        else if xo = 215 ∨ xo = 247 then Mem.write8 m ea (rS.extractLsb' 0 8)
        else if xo = 407 ∨ xo = 439 then Mem.write16 m ea (rS.extractLsb' 0 16)
        else if xo = 662 then Mem.write32 m ea (bswap32 rS)
        else Mem.write16 m ea (rS.extractLsb' 0 8 ++ rS.extractLsb' 8 8)
      let s' := { s with mem := m' }
      (if upd then s'.setGpr a ea else s').next
    | 535 => fpMem s 0 false d a (ra0 + rB)                                  -- lfsx
    | 567 => fpMem s 0 true d a (rA + rB)                                    -- lfsux
    | 599 => fpMem s 1 false d a (ra0 + rB)                                  -- lfdx
    | 631 => fpMem s 1 true d a (rA + rB)                                    -- lfdux
    | 663 => fpMem s 2 false d a (ra0 + rB)                                  -- stfsx
    | 695 => fpMem s 2 true d a (rA + rB)                                    -- stfsux
    | 727 => fpMem s 3 false d a (ra0 + rB)                                  -- stfdx
    | 759 => fpMem s 3 true d a (rA + rB)                                    -- stfdux
    | 983 => fpMem s 4 false d a (ra0 + rB)                                  -- stfiwx
    | _ => s.fault
  | 32 | 33 | 34 | 35 | 40 | 41 | 42 | 43 =>                                 -- loads
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + si
    if !isRam ea then s.external else
    let m := s.mem
    let v : W :=
      if op ≤ 33 then Mem.read32 m ea
      else if op ≤ 35 then (Mem.read8 m ea).setWidth 32
      else if op ≤ 41 then (Mem.read16 m ea).setWidth 32
      else (Mem.read16 m ea).signExtend 32
    let s' := s.setGpr d v
    (if upd then s'.setGpr a ea else s').next
  | 36 | 37 | 38 | 39 | 44 | 45 =>                                           -- stores
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + si
    if !isRam ea then s.external else
    let m := s.mem
    let m' :=
      if op ≤ 37 then Mem.write32 m ea rS
      else if op ≤ 39 then Mem.write8 m ea (rS.extractLsb' 0 8)
      else Mem.write16 m ea (rS.extractLsb' 0 16)
    let s' := { s with mem := m' }
    (if upd then s'.setGpr a ea else s').next
  | 46 =>                                                                    -- lmw
    let ea := ra0 + si
    if !isRam ea then s.external else
    ((List.range (32 - fld w 6 10)).foldl (fun t k =>
      t.setGpr (reg (fld w 6 10 + k)) (Mem.read32 s.mem (ea + BitVec.ofNat 32 (4 * k)))) s).next
  | 47 =>                                                                    -- stmw
    let ea := ra0 + si
    if !isRam ea then s.external else
    ({ s with mem := (List.range (32 - fld w 6 10)).foldl (fun m k =>
      Mem.write32 m (ea + BitVec.ofNat 32 (4 * k)) (s.gpr (reg (fld w 6 10 + k)))) s.mem }).next
  | 48 => fpMem s 0 false d a (ra0 + si)                                     -- lfs
  | 49 => fpMem s 0 true d a (rA + si)                                       -- lfsu
  | 50 => fpMem s 1 false d a (ra0 + si)                                     -- lfd
  | 51 => fpMem s 1 true d a (rA + si)                                       -- lfdu
  | 52 => fpMem s 2 false d a (ra0 + si)                                     -- stfs
  | 53 => fpMem s 2 true d a (rA + si)                                       -- stfsu
  | 54 => fpMem s 3 false d a (ra0 + si)                                     -- stfd
  | 55 => fpMem s 3 true d a (rA + si)                                       -- stfdu
  | 56 | 57 | 60 | 61 =>                                                     -- psq_l, psq_lu, psq_st, psq_stu
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + (w.extractLsb' 0 12).signExtend 32
    if op ≤ 57 then psqLoad s d a upd ea (fld w 16 16 = 1) (fld w 17 19)
    else psqStore s d a upd ea (fld w 16 16 = 1) (fld w 17 19)
  | 59 => fp59 w s
  | 63 => fp63 w s
  | _ => s.fault

/-- One machine step. Instructions come from the image, not from guest memory. -/
def step (img : Image) (s : State) : State :=
  if s.status ≠ 0 then s else
  match img.fetch s.pc with
  | none => s.fault
  | some w => exec w s

def run (img : Image) : Nat → State → State
  | 0, s => s
  | n + 1, s => run img n (step img s)

end Spec.Ppc
