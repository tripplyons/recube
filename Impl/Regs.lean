import Spec

/-! Editable. Register names for recompiled blocks. -/
namespace Impl
open Spec Arm

/-- Register `n` as a block register. -/
def R (n : Nat) (h : n ≤ 26 ∧ n ≠ 18 := by decide) : Reg := ⟨⟨n, by omega⟩, h⟩

abbrev x0 : Reg := R 0
abbrev x1 : Reg := R 1
abbrev x2 : Reg := R 2
abbrev x3 : Reg := R 3
abbrev x4 : Reg := R 4
abbrev x5 : Reg := R 5
abbrev x6 : Reg := R 6
abbrev x7 : Reg := R 7
abbrev x8 : Reg := R 8
abbrev x9 : Reg := R 9
abbrev x10 : Reg := R 10
abbrev x11 : Reg := R 11
abbrev x12 : Reg := R 12
abbrev x13 : Reg := R 13
abbrev x14 : Reg := R 14
abbrev x15 : Reg := R 15

end Impl
