# Recube

Recube is a static recompiler for GameCube games. It translates the PowerPC (Gekko) code
of a GameCube DOL file into AArch64 assembly ahead of time, and links it into a native
macOS executable. The recompiler is written in Lean 4, and Lean checks a proof that the
code it emits behaves as the guest program does.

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
- The game host, `runtime/host/`. It performs in C the single instructions that the
  model hands to the guest's environment, and it stands in for the console's hardware.
- `tools/prelink.py`, which links a game's relocatable modules into the DOL before
  the recompiler reads it.

The theorem also does not say that a block returns.

## Layout

| Path | Contents |
| --- | --- |
| `Spec.lean`, `Spec/` | The correctness statement and the two machine models. |
| `Impl.lean`, `Impl/` | The recompiler. `Impl.lean` describes its structure. |
| `Proof.lean`, `Proof/` | The proof. `Proof.lean` lists the modules in order. |
| `Main.lean` | The `recube` command. |
| `runtime/` | The dispatcher, the bare runner `bare.c`, and the game host in `host/`. |
| `bench/` | Four guest benchmark programs and the script that runs them. |
| `tools/` | Scripts that make DOL files from discs and ELF files, and a check of the assembly printer. |

Where a `Proof` module covers one `Impl` module, the two have the same name.

## Build

The project needs an Apple silicon Mac with the Xcode command-line tools and
[elan](https://github.com/leanprover/elan). `lean-toolchain` selects Lean 4.28.0.

    lake build

This builds the recompiler and checks the whole proof. It takes about one minute.

## Recompile a program

    .lake/build/bin/recube --bare program.dol out
    out/game program.dol

`recube` writes the assembly to `out/blocks_N.s` and the executable to `out/game`. Run it
from the repository root, because it reads the runtime sources from `runtime/`. With
`--bare`, the executable gives the guest no environment. It runs the DOL and prints the
final guest state when the guest stops.

## Recompile a game

    tools/prelink.py DISC out
    .lake/build/bin/recube out/game.dol out
    out/game DISC

`DISC` is a disc image in ISO (GCM) or CISO format. `prelink.py` takes the boot DOL from
the disc and adds two kinds of code that the recompiler must see ahead of time: the
disc's relocatable modules (REL files), each linked at a fixed address, and the
exception vector code that the OS copies to low memory. It finds the OS functions that
link and unlink a module by the memory they write, so the disc needs no symbol map. If
the disc has link maps, `out/symbols.txt` holds their symbols, and the host uses them
in its reports.

Without `--bare`, the executable contains the game host and a copy of `out/game.dol`.
All guest code runs as recompiled blocks. The host emulates the hardware: the video,
disc, serial, external, and audio interfaces, the DSP, and the graphics processor, which
it renders with Metal. After a change to the host, `runtime/link.sh out` links again
without a new recompilation.

    out/game DISC [options]

| Option | Effect |
| --- | --- |
| `--scale N` | Render at N times the console's resolution. The default is 2. |
| `--card FILE` | Memory card image for slot A. `none` leaves the slot empty. The default is `~/Library/Application Support/recube/GAMEID.raw`. |
| `--volume X` | Sound output volume from 0 to 1. |
| `--headless` | Run without a window and without sound output. |
| `--frames N`, `--seconds N` | Stop after N frames, or after N seconds of guest time. |
| `--speed X` | Run guest time X times as fast as real time. |
| `--dump DIR`, `--dump-every N` | Write every Nth frame to DIR as a PNG file. |
| `--wav FILE` | Write the sound output to FILE. |
| `--script FILE` | Scripted controller input. `runtime/host/input.c` gives the format. |

`GC_LOG=cpu,mmio,pi,vi,di,si,exi,dsp,ai,gx,os` in the environment selects log
categories. When the guest stops, the host prints the guest state and a call stack.

The first game controller that macOS reports drives port 1. So does the keyboard:

| Keys | Controller |
| --- | --- |
| Arrow keys, with shift to walk | Control stick |
| I J K L | C stick |
| X, Z, C, S | A, B, X, Y |
| D, Q, W | Z, L, R |
| Return | Start |
| T F G H | Directional pad |

### What works

The test game is The Legend of Zelda: The Wind Waker (USA). Scripted runs boot it,
format a memory card, create a save file, start a new game, and play the opening on
Outset Island with sound. They then walk and swim around the island, save from the
pause menu, and load that save after a restart. On an Apple M3 Max the game
runs at its full 30 frames per second in a window and uses about 65% of one core. With
`--speed 3` the island runs at about 1.6 times real time, so the margin for heavier
scenes is small. Later parts of the game are not tested.

The host has no code for one game. Where games differ, it selects by what the game
does and reports what it does not support:

- Sound needs a high-level model of the program that the game loads into the DSP. The
  host picks the model by a hash of the program (`runtime/host/dsp.c`). It has one
  model, for the build of Nintendo's JAudio ("Zelda") program in The Wind Waker. A game
  with another program gets a warning and no sound, and it can wait forever for the
  DSP.
- The recompiler sees only code that is on the disc as a DOL or a REL file. A game that
  builds code at run time, or that loads code in another format, stops with "no
  recompiled code at this pc".
- The host prints a warning at a hardware register or a graphics command that it does
  not handle, and it goes on.
- Video timing follows the format that the game selects, NTSC or PAL. No PAL game has
  run on the host yet.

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
