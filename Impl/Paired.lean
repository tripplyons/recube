import Impl.Float

/-! Paired-single arithmetic, moves, and merges (opcode 4). -/
namespace Impl
open Spec Arm

/-- Load slot 0 (`one` false) or slot 1 of guest FPR `i` into `d`. -/
def ldS (d : FReg) (i : Fin 32) (one : Bool) : Instr := if one then .fldrC d (ps1K i) else ldF d i

/-- One slot of a paired-single A-form: operands loaded by `a` into d0, `b` into d1,
`c` into d2; result in d0, rounded to single precision except for `ps_sel`. -/
def psCore (k : Nat) (a b c : Instr) : Option (List Instr) :=
  match k with
  | 18 => some ([a, b, .fop2 .div true 0 0 1] ++ roundS0)
  | 20 => some ([a, b, .fop2 .sub true 0 0 1] ++ roundS0)
  | 21 => some ([a, b, .fop2 .add true 0 0 1] ++ roundS0)
  | 25 => some ([a, c, .fop2 .mul true 0 0 2] ++ roundS0)
  | 28 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ roundS0)
  | 29 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ roundS0)
  | 30 => some ([a, b, c, .fop3 .nmsub 0 0 2 1] ++ roundS0 ++ negNum0)
  | 31 => some ([a, b, c, .fop3 .madd 0 0 2 1] ++ roundS0 ++ negNum0)
  | 23 => some [a, b, c, .fcmpZ 0, .fcsel 0 2 1 .ge]
  | 26 => some ([b, .fop1 .sqrt 1 1] ++ oneD 0 ++ [.fop2 .div true 0 0 1] ++ roundS0)
  | 24 => some (oneD 0 ++ [b, .fop2 .div true 0 0 1] ++ roundS0)
  | _ => none

/-- Slot 0 into d4, slot 1 into d0, then both into rD. -/
def psBoth (w : W) (s0 s1 : List Instr) : List Instr :=
  s0 ++ [.fop1 .mov 4 0] ++ s1 ++ [stF (rD w) 4, stF1 (rD w) 0] ++ advance

def psSlot (w : W) (k : Nat) (sa sb sc : Bool) : Option (List Instr) :=
  psCore k (ldS 0 (rA w) sa) (ldS 1 (rB w) sb) (ldS 2 (rC w) sc)

def paired (w : W) : Option (List Instr) :=
  if fld w 31 31 = 1 then none else
  let a := rA w
  let b := rB w
  let c := rC w
  let both := fun (s0 s1 : Option (List Instr)) => do
    let x ← s0
    let y ← s1
    pure (psBoth w x y)
  match fld w 26 30 with
  | 10 => both (psSlot w 21 false true false) (some ([ldS 0 c true] ++ roundS0))
  | 11 => both (some ([ldS 0 c false] ++ roundS0)) (psSlot w 21 false true false)
  | 12 => both (psSlot w 25 false false false) (psSlot w 25 true false false)
  | 13 => both (psSlot w 25 false false true) (psSlot w 25 true false true)
  | 14 => both (psSlot w 29 false false false) (psSlot w 29 true true false)
  | 15 => both (psSlot w 29 false false true) (psSlot w 29 true true true)
  | 18 | 20 | 21 | 23 | 24 | 25 | 26 | 28 | 29 | 30 | 31 =>
    both (psSlot w (fld w 26 30) false false false) (psSlot w (fld w 26 30) true true true)
  | _ =>
  match fld w 21 30 with
  | 0 | 32 => some (fpCompare (fld w 6 8) a b ++ advance)
  | 40 => some (psBoth w [ldS 0 b false, .fop1 .neg 0 0] [ldS 0 b true, .fop1 .neg 0 0])
  | 72 => some (psBoth w [ldS 0 b false] [ldS 0 b true])
  | 264 => some (psBoth w [ldS 0 b false, .fop1 .abs 0 0] [ldS 0 b true, .fop1 .abs 0 0])
  | 528 => some (psBoth w [ldS 0 a false] [ldS 0 b false])
  | 560 => some (psBoth w [ldS 0 a false] [ldS 0 b true])
  | 592 => some (psBoth w [ldS 0 a true] [ldS 0 b false])
  | 624 => some (psBoth w [ldS 0 a true] [ldS 0 b true])
  | 1014 => some needEnv
  | _ => none

end Impl
