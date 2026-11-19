import Impl.Recompile

/-! The recompiler: Gekko machine code to AArch64 blocks.

`Impl.translate` gives the code for one guest instruction word. It loads its operands
from the context, computes the result with AArch64 operations that mirror
`Spec.Ppc.exec`, and stores the results. An instruction that accesses guest memory first
checks that the address is in main RAM, and stops for the environment when it is not.

`Impl.recompile` builds one block for every text address whose instruction it can
translate, so control that arrives anywhere has code. A block that starts at the entry
point or at a branch leader holds up to 64 consecutive guest instructions. It writes the
guest PC only before its last instruction and when it stops early for the environment.
Every block ends with a tail that jumps to the block of a direct branch target or of the
next instruction, so those paths do not return to the dispatcher. -/
