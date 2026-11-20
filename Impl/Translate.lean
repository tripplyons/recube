import Impl.Plain
import Impl.Psq

/-! The translation of one guest instruction word. -/
namespace Impl
open Spec Arm

/-- Instructions that access guest memory. -/
def memOp (w : W) : Option Tr :=
  match fld w 0 5 with
  | 31 =>
    match fld w 21 30 with
    | 23 => loadOp (eaX w false) w 4 false
    | 55 => loadOp (eaX w true) w 4 true
    | 87 => loadOp (eaX w false) w 1 false
    | 119 => loadOp (eaX w true) w 1 true
    | 151 => storeOp (eaX w false) w 4 false
    | 183 => storeOp (eaX w true) w 4 true
    | 215 => storeOp (eaX w false) w 1 false
    | 247 => storeOp (eaX w true) w 1 true
    | 279 => loadOp (eaX w false) w 2 false
    | 311 => loadOp (eaX w true) w 2 true
    | 343 => loadOp (eaX w false) w 3 false
    | 375 => loadOp (eaX w true) w 3 true
    | 407 => storeOp (eaX w false) w 2 false
    | 439 => storeOp (eaX w true) w 2 true
    | 790 => loadOp (eaX w false) w 5 false
    | 534 => loadOp (eaX w false) w 6 false
    | 918 => storeOp (eaX w false) w 5 false
    | 662 => storeOp (eaX w false) w 6 false
    | 535 => fpMemOp (eaX w false) w 0 false
    | 567 => fpMemOp (eaX w true) w 0 true
    | 599 => fpMemOp (eaX w false) w 1 false
    | 631 => fpMemOp (eaX w true) w 1 true
    | 663 => fpMemOp (eaX w false) w 2 false
    | 695 => fpMemOp (eaX w true) w 2 true
    | 727 => fpMemOp (eaX w false) w 3 false
    | 759 => fpMemOp (eaX w true) w 3 true
    | 983 => fpMemOp (eaX w false) w 4 false
    | 1014 => some (memTr (eaLine w) (zeroLine ++ advance))
    | _ => none
  | 32 => loadOp (eaD w false) w 4 false
  | 33 => loadOp (eaD w true) w 4 true
  | 34 => loadOp (eaD w false) w 1 false
  | 35 => loadOp (eaD w true) w 1 true
  | 36 => storeOp (eaD w false) w 4 false
  | 37 => storeOp (eaD w true) w 4 true
  | 38 => storeOp (eaD w false) w 1 false
  | 39 => storeOp (eaD w true) w 1 true
  | 40 => loadOp (eaD w false) w 2 false
  | 41 => loadOp (eaD w true) w 2 true
  | 42 => loadOp (eaD w false) w 3 false
  | 43 => loadOp (eaD w true) w 3 true
  | 44 => storeOp (eaD w false) w 2 false
  | 45 => storeOp (eaD w true) w 2 true
  | 46 => some (memTr (eaD w false) (multiple lmwStep w ++ advance))
  | 47 => some (memTr (eaD w false) (multiple stmwStep w ++ advance))
  | 56 | 57 | 60 | 61 => some (psqOp w)
  | 48 => fpMemOp (eaD w false) w 0 false
  | 49 => fpMemOp (eaD w true) w 0 true
  | 50 => fpMemOp (eaD w false) w 1 false
  | 51 => fpMemOp (eaD w true) w 1 true
  | 52 => fpMemOp (eaD w false) w 2 false
  | 53 => fpMemOp (eaD w true) w 2 true
  | 54 => fpMemOp (eaD w false) w 3 false
  | 55 => fpMemOp (eaD w true) w 3 true
  | _ => none

/-- Code for one instruction word, without the MSR[FP] check. -/
def translateCore (w : W) : Option Tr :=
  match memOp w with
  | some t => some t
  | none => (plainOp w).map fun body => { body }

/-- Code for one instruction word. -/
def translate (w : W) : Option Tr :=
  (translateCore w).map fun t => { t with fp := Ppc.usesFp w }

end Impl
