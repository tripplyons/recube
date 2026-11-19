import Spec.Arm.Instr
import Spec.Arm.State
import Spec.Arm.Exec

/-! A model of the AArch64 subset that recompiled blocks use.

Each constructor of `Instr` prints as one real instruction (see `Spec.Render`), and its
semantics below follow the Arm Architecture Reference Manual pseudocode for that
instruction. Data instructions use the 32-bit W registers, except `smull`, `umull` and
`lsr64`. Writing a W register zeroes the upper 32 bits of the X register.

Fixed registers, which the model does not let a block name: x18 (reserved by macOS),
x27 (context base), x28 (guest memory base), x29, x30 (return address) and sp.
Guest memory is reached only through `[x28, wN, uxtw]` addressing and the context only
through `[x27, #imm]`, so the two regions are modeled separately.

SIMD&FP registers v0-v31 are modeled by their low 64 bits. Writing an S register zeroes
bits 32-63. Floating-point semantics come from `Spec.Fp` and assume the default FPCR,
which the runtime never changes. -/
