import Spec.Image
import Spec.Fp

/-! The Gekko machine state, the condition register, and integer arithmetic.
`Spec.Ppc` describes the model. -/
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

end Spec.Ppc
