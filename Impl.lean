import Impl.Recompile

/-! The recompiler: Gekko machine code to AArch64 blocks.

`Impl.translate` gives the code for one guest instruction word. It loads its operands
from the context, computes the result with AArch64 operations that mirror
`Spec.Ppc.exec`, and stores the results. An instruction that accesses guest memory first
checks that the address is in main RAM, and stops for the environment when it is not.

`Impl.recompile` builds one block for every text address whose instruction it can
translate, so control that arrives anywhere has code. A block that starts at the entry
point or at a branch leader holds up to 64 consecutive guest instructions.
Common direct branches jump straight to the successor block. They write the guest PC
to the context when returning to the dispatcher. Floating-point instructions share an
enable check until an instruction can change MSR. -/
