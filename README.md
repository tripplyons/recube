# Recube

Recube is a static recompiler for GameCube games. It translates a game's PowerPC (Gekko)
code into AArch64 assembly ahead of time and links it into a native macOS executable.
The recompiler is written in Lean 4, and Lean checks a proof that the code it emits
behaves as the guest code does.

<p align="center">
  <img src="docs/window.png" width="640" alt="The Wind Waker running in a macOS window">
</p>

<p align="center">
  <img src="docs/title.jpg" width="24%" alt="Title screen">
  <img src="docs/lookout.jpg" width="24%" alt="Opening scene on Outset Island">
  <img src="docs/swim.jpg" width="24%" alt="Swimming at the dock">
  <img src="docs/save.jpg" width="24%" alt="Saving from the pause menu">
</p>

<p align="center">
  <img src="docs/melee-title.jpg" width="24%" alt="Super Smash Bros. Melee title screen">
  <img src="docs/melee-select.jpg" width="24%" alt="Character selection">
  <img src="docs/melee-match.jpg" width="24%" alt="A Classic mode match">
  <img src="docs/melee-attract.jpg" width="24%" alt="A demonstration match">
</p>

The pictures show The Legend of Zelda: The Wind Waker and Super Smash Bros. Melee, the
two games tested so far. The first is The Wind Waker's window on an Apple M3 Max. The
others are frames that the host wrote with `--dump`.

## How it works

Recube translates the game once, before it runs. No guest code is interpreted or
translated while the game plays.

```mermaid
flowchart LR
    disc[("Disc image")] --> prelink["tools/prelink.py"]
    prelink --> dol["game.dol<br>boot code, modules,<br>exception vectors"]
    dol --> recube["recube<br>proved in Lean"]
    recube --> asm["AArch64<br>assembly"]
    asm --> clang["clang"]
    runtime["runtime/<br>dispatcher and host"] --> clang
    clang --> game["out/game"]
```

1. `tools/prelink.py` reads the disc and makes one DOL file. It holds the boot code,
   the game's relocatable modules linked at fixed addresses, and the exception vector
   code that the OS copies to low memory.
2. `recube` translates the code in that DOL, block by block, to AArch64 assembly.
3. `clang` assembles the blocks and links them with the runtime.

```mermaid
flowchart LR
    blocks["Recompiled blocks<br>all guest code"] <--> dispatch["Dispatcher"]
    dispatch <--> host["Game host<br>emulated hardware"]
    host --> video["Metal<br>video"]
    host --> sound["Core Audio<br>sound"]
    input["Keyboard or<br>controller"] --> host
    files[("Disc image and<br>memory card")] <--> host
```

In the running game, a block jumps straight to the next block when the target is known,
and returns to the dispatcher when it is not. A block also returns when it reaches an
instruction that the processor model leaves to the environment, such as an access to a
hardware register. The host performs that one instruction in C. The host also stands
in for the console's hardware: the video, disc, serial, external, and audio interfaces,
the DSP, and the graphics processor.

## Get started

You need an Apple silicon Mac, the Xcode command-line tools,
[elan](https://github.com/leanprover/elan), and a disc image in ISO (GCM) or CISO
format. Run these commands from the repository root.

    lake build
    tools/prelink.py DISC out
    .lake/build/bin/recube out/game.dol out
    out/game DISC

`lake build` builds the recompiler and checks the whole proof in about one minute. For
The Wind Waker, `recube` takes about three minutes and writes 3 GB of assembly to
`out`. For Super Smash Bros. Melee it takes about 70 seconds and writes 1.5 GB.

The keyboard drives controller port 1. So does the first game controller that macOS
reports.

| Keys | Controller |
| --- | --- |
| Arrow keys, with shift to walk | Control stick |
| I J K L | C stick |
| X, Z, C, S | A, B, X, Y |
| D, Q, W | Z, L, R |
| Return | Start |
| T F G H | Directional pad |

<details>
<summary>Options of <code>out/game</code></summary>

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
After a change to the host, `runtime/link.sh out` links again without a new
recompilation.

</details>

## What works

Scripted runs of The Wind Waker (USA) boot the game, format a memory card, start a new
game, and play the opening on Outset Island with sound. They walk and swim around the
island, save from the pause menu, and load that save after a restart. The game has
also been played by hand in the window, and its sound plays correctly. Later parts of
the game are not tested.

On an Apple M3 Max the game runs at its full 30 frames per second and uses about 65% of
one core. With `--speed 3` the island runs at about 1.6 times real time, so the margin
for heavier scenes is small.

Scripted runs of Super Smash Bros. Melee (USA, revision 2) boot the game, format a
memory card, create the save data, and load it after a restart. They play the opening
movie, go through the menus to a Classic mode match, and play the match at the game's
60 frames per second. The match has sound. A spectrum of the recorded output shows
continuous music, but nobody has listened to this game's sound yet, and nobody has
played the game by hand. The other game modes are not tested.

The host has no code for one game, but only two games have run on it. Expect these
limits with another game:

- Sound needs a model of the program that the game loads into the DSP. The host has
  two: the build of Nintendo's JAudio program in The Wind Waker, and the build of the
  SDK's AX program in Super Smash Bros. Melee. Another program gets a warning and no
  sound, and the game can wait forever for the DSP. The AX model resamples with linear
  interpolation where AX uses a filter, and it leaves out the initial time delay.
- The recompiler sees only code that is on the disc as a DOL or a REL file. A game that
  builds code at run time stops with "no recompiled code at this pc".
- The host warns at a hardware register or a graphics command that it does not handle,
  and goes on.
- No PAL game has run on the host.

## What is proved

`Proof.recompile_correct : Spec.RecompCorrect Impl.recompile`

For every DOL image, take any block of the recompiled program and start it at its guest
entry address. If the block returns, the guest state it leaves is a state that the
PowerPC model reaches from the start state in some number of steps. `Spec.lean` gives
the exact statement. The theorem does not say that a block returns.

The proof uses Lean's three standard axioms and nothing else. `Proof.lean` checks this
on every build, so a `sorry`, a new axiom, or `native_decide` fails the build.

The theorem says that the recompiler agrees with the models. These parts are trusted,
not proved:

- The models, `Spec/Ppc` for the Gekko and `Spec/Arm` for the AArch64 subset. They
  leave out exceptions and interrupts, FPSCR rounding modes and flags, and code that
  changes after load.
- `Spec/Render.lean`, which prints the proved program as assembly, and the assembler
  and linker that follow it.
- Everything in `runtime/` and `tools/`: the dispatcher, the game host, and the
  prelinker.

## Repository

| Path | Contents |
| --- | --- |
| `Spec.lean`, `Spec/` | The correctness statement and the two machine models. |
| `Impl.lean`, `Impl/` | The recompiler. |
| `Proof.lean`, `Proof/` | The proof. A `Proof` module that covers one `Impl` module has the same name. |
| `Main.lean` | The `recube` command. |
| `runtime/` | The dispatcher, the bare runner `bare.c`, and the game host in `host/`. |
| `tools/` | The prelinker, scripts that make DOL files from discs and ELF files, and a check of the assembly printer. |
| `bench/` | Four guest benchmark programs and the script that runs them. |

`recube --bare program.dol out` recompiles a program without the game host. `out/game
program.dol` then runs it and prints the final guest state. `bench/run.sh` runs the
four benchmarks this way and prints each result and its fastest time.
