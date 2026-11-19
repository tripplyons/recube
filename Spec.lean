import Spec.Image
import Spec.Fp
import Spec.Ppc
import Spec.Arm

/-! What it means for a recompiled program to be correct.

This file and the modules it imports are the statement that Lean checks the proof in
`Proof/` against. To know what is proved, read these and nothing else. `Spec.Render`,
which prints a program as assembly, is trusted in the same way, but no theorem mentions it.

The runtime keeps the guest state in 2048 32-bit context slots and guest memory:
slots 0-31 hold r0-r31, then CR (32), XER (33), LR (34), CTR (35), PC (36), the status
word (37), FPSCR (38), MSR (39) and SR0-SR15 (40-55). Slots 64-127 hold paired-single
slot 0 of f0-f31 and slots 128-191 slot 1, each value as two words, low word first.
Slots 1024-2047 hold SPR 0-1023. The other slots are scratch space for recompiled code.

The dispatcher (runtime/dispatch.S) repeats: if the status word is nonzero, stop;
otherwise call the block whose entry is the guest PC, or abort if there is none.
`RecompCorrect` says that every block, started at its entry with a running guest,
can only return in a state the guest reaches by some number of `Ppc.step`s. Because a
halted or faulted guest stays put, a run that stops prints the same final state the
specification computes. -/
namespace Spec

/-- The guest state that an AArch64 state represents. -/
def toPpc (s : Arm.State) : Ppc.State where
  gpr i := s.ctx ⟨i.val, by omega⟩
  ps0 i := s.ctx ⟨65 + 2 * i.val, by omega⟩ ++ s.ctx ⟨64 + 2 * i.val, by omega⟩
  ps1 i := s.ctx ⟨129 + 2 * i.val, by omega⟩ ++ s.ctx ⟨128 + 2 * i.val, by omega⟩
  cr := s.ctx 32
  xer := s.ctx 33
  lr := s.ctx 34
  ctr := s.ctx 35
  fpscr := s.ctx 38
  msr := s.ctx 39
  pc := s.ctx 36
  status := s.ctx 37
  sr i := s.ctx ⟨40 + i.val, by omega⟩
  spr i := s.ctx ⟨1024 + i.val, by omega⟩
  mem := s.mem

/-- Every block of `p` simulates the guest program `img`. -/
def ProgramCorrect (img : Image) (p : Arm.Program) : Prop :=
  ∀ (j : Nat) (b : Arm.Block), p.blocks[j]? = some b →
  ∀ s t : Arm.State, (toPpc s).pc = b.entry → (toPpc s).status = 0 →
    Arm.Run p j 0 s t → ∃ k, toPpc t = Ppc.run img k (toPpc s)

/-- The correctness statement: the recompiler is correct for every image. -/
def RecompCorrect (recompile : Image → Arm.Program) : Prop :=
  ∀ img, ProgramCorrect img (recompile img)

end Spec
