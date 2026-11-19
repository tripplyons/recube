import Proof.Recompile

/-! The proof that `Impl.recompile` meets `Spec.RecompCorrect`.

The modules follow the recompiler from the bottom up:

* `Proof.Bits`: bit-vector facts that connect AArch64 operations to PowerPC semantics.
* `Proof.State`, `Proof.Exec`: the AArch64 state and each instruction form as rewriting
  rules, so that `simp` runs straight-line code.
* `Proof.Integer`, `Proof.Float`, `Proof.Paired`, `Proof.Plain`: every instruction that
  does not access guest memory simulates `Spec.Ppc.exec`.
* `Proof.Contract`: `TrOk`, the contract for the code of one guest instruction.
* `Proof.FloatMemory`, `Proof.Memory`, `Proof.Psq`: every memory access meets `TrOk`.
* `Proof.Translate`: every result of `Impl.translate` meets `TrOk`.
* `Proof.Block`: a block simulates its guest instructions in order.
* `Proof.Recompile`: block tails jump only to blocks for the current guest PC, which
  gives `Proof.recompile_correct`. -/

/-- The theorem, with its statement and its subject spelled out. -/
example : Spec.RecompCorrect Impl.recompile := Proof.recompile_correct

/-! The proof uses only Lean's three standard axioms. The build fails if that changes,
for example through `sorry`, a new `axiom`, or `native_decide`. -/

/-- info: 'Proof.recompile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Proof.recompile_correct
