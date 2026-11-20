import Spec.Ppc.Basic
import Spec.Ppc.Float
import Spec.Ppc.Exec

/-! Semantics of the modeled Gekko (PowerPC 750CL) instructions.

The status word is 0 while running, 1 after `sc`, 2 after a fault, and 3 when the
guest needs its environment: an access outside main RAM (see `isRam`), `mftb`, the
decrementer and time base SPRs, a DMA start through DMAL, `dcbz_l`, traps,
paired-single quantization types 1-3, which the hardware leaves undefined, and a
floating-point instruction while MSR[FP] is clear. A status
3 stop leaves the PC on that instruction and changes nothing else, so an environment can
perform the instruction and resume. Once the status is nonzero, the machine stops.

Faults (status 2): undefined encodings, OE=1 (overflow-recording) forms, `lwarx`,
`stwcx.`, `mcrfs` and `mcrxr`.

Not modeled: exceptions and interrupts (`rfi` is modeled as a branch that restores
MSR; the environment takes exceptions between instructions), MSR bits other than FP,
the paired-singles enable in HID2, address translation, and caches
(cache operations other than `dcbz` do nothing). Floating point follows `Spec.Fp`, with
the deviations listed there; the FPSCR changes only through `mtfsf`, `mtfsfi`, `mtfsb0`
and `mtfsb1`, and single-precision multiplies do not round frC to 25 bits. -/
