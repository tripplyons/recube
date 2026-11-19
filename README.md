# GameCube static recompiler

This project translates the PowerPC (Gekko) code of a GameCube DOL file into AArch64
assembly ahead of time, and links it into a native macOS executable. The recompiler is
written in Lean 4, and Lean checks a proof that the code it emits behaves as the guest
program does.

## What is proved

`Proof.recompile_correct : Spec.RecompCorrect Impl.recompile`

For every DOL image, take any block of the recompiled program and start it at its guest
entry address with a running guest. If the block returns, the guest state it leaves is
a state that the PowerPC model reaches from the start state in some number of steps.
`Spec.lean` gives the exact statement.

The proof uses Lean's three standard axioms and nothing else. `Proof.lean` checks this
on every build, so a `sorry`, a new axiom, or `native_decide` fails the build.

## What is trusted

The theorem says the recompiler agrees with the models. These parts are not proved:

- The models: `Spec/Ppc` for the Gekko and `Spec/Arm` for the AArch64 subset. Their
  module comments list what they leave out. The main gaps are exceptions and
  interrupts, FPSCR rounding modes and flags, and code that changes after load, because
  the model fetches instructions from the DOL and not from guest memory.
- `Spec/Render.lean`, which prints the proved program as assembly, and the assembler
  and linker that follow it.
- The runtime in `runtime/`: the dispatcher, the DOL loader, and block lookup.
- The game host, `runtime/host.c`, which performs in C the instructions that the model
  hands to the guest's environment.

The theorem also does not say that a block returns.

## Layout

| Path | Contents |
| --- | --- |
| `Spec.lean`, `Spec/` | The correctness statement and the two machine models. |
| `Impl.lean`, `Impl/` | The recompiler. `Impl.lean` describes its structure. |
| `Proof.lean`, `Proof/` | The proof. `Proof.lean` lists the modules in order. |
| `Main.lean` | The `recomp` command. |
| `runtime/` | The dispatcher and the two front ends, `bare.c` and `host.c`. |
| `bench/` | Four guest benchmark programs and the script that runs them. |
| `tools/` | Scripts that make DOL files, and a check of the assembly printer. |

Where a `Proof` module covers one `Impl` module, the two have the same name.

## Build

The project needs an Apple silicon Mac with the Xcode command-line tools and
[elan](https://github.com/leanprover/elan). `lean-toolchain` selects Lean 4.28.0.

    lake build

This builds the recompiler and checks the whole proof. It takes about one minute.

## Recompile a program

    .lake/build/bin/recomp game.dol out
    out/game game.dol

`recomp` writes the assembly to `out/blocks.s` and the executable to `out/game`. Run it
from the repository root, because it reads the runtime sources from `runtime/`. The
executable loads the same DOL into guest memory at startup.

The executable contains the game host. The host supplies the time base, the
decrementer, the uncached RAM mirror, and the locked cache. It stops with a report at
the first instruction it cannot perform, such as a hardware register access, so
commercial games do not run to completion yet. `out/game game.dol 60` changes the time
limit from 20 to 60 seconds.

`recomp --bare` links the bare runner in place of the host. The bare runner gives the
guest no environment and prints the final guest state when the guest stops.

`tools/ciso_dol.py DISC OUT.dol` extracts the boot DOL from a disc image.

## Benchmarks

    bench/run.sh

The script recompiles each benchmark with `--bare`, runs it five times, and prints the
guest result in r3, a hash of main RAM, and the fastest run time. Emitted code keeps
guest registers in memory. A block jumps straight to the block of a direct branch
target or of the next instruction, and returns to the dispatcher for other targets.

`bench/build.sh` rebuilds the benchmark DOLs from `bench/src`. It needs Homebrew LLVM
with lld for the PowerPC target.

## Check the assembly printer

    lake env lean --run tools/RenderCheck.lean | clang -c -x assembler -o /dev/null -

This prints one block with the integer, memory, and branch instruction forms. The
assembler rejects any form that `Spec.Render` does not print as valid assembly. The
check does not cover the floating-point forms.
