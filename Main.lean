import Impl
import Spec.Render

/-! `recomp [--bare] game.dol outdir`: recompile a DOL and link it with the runtime.

It writes the recompiled blocks as assembly to `outdir/blocks_N.s`, in parts of
`partBlocks` blocks because the assembler limits the size of one file, and the block
table to `outdir/blocks_table.s`. It assembles each file, and then runs
`runtime/link.sh` to produce `outdir/game`. By default
the executable contains the game host (`runtime/host/`) and a copy of the DOL, and
`outdir/game DISC` runs the game. With `--bare` it has no environment: `outdir/game
game.dol` runs the DOL and prints the final guest state when the guest stops
(`runtime/bare.c`); the benchmarks use this form.

For a game, `game.dol` is the output of `tools/prelink.py`, which adds the disc's
relocatable modules and the exception vector code to the boot DOL.

Run it from the repository root, because it reads the runtime sources from `runtime/`. -/

/-- Blocks in one assembly file. -/
def partBlocks : Nat := 200000

/-- Assembler processes that run at the same time. -/
def assemblers : Nat := 6

def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

def main (args : List String) : IO UInt32 := do
  let (bare, args) := match args with
    | "--bare" :: rest => (true, rest)
    | _ => (false, args)
  let [dol, out] := args | fail "usage: recomp [--bare] game.dol outdir"
  let t0 ← IO.monoMsNow
  let stamp (what : String) : IO Unit := do
    IO.eprintln s!"[{(← IO.monoMsNow) - t0} ms] {what}"
  let some img := Spec.Dol.parse (← IO.FS.readBinFile dol) | fail s!"{dol}: not a valid DOL"
  let pcs := Impl.textPCs img
  let untranslated := pcs.filter fun pc => (img.fetch pc >>= Impl.translate).isNone
  stamp s!"text words: {pcs.length}, untranslated: {untranslated.length}"
  let prog := Impl.recompile img
  stamp s!"recompiled {prog.blocks.size} blocks"
  let dir := System.FilePath.mk out
  IO.FS.createDirAll dir
  for f in ← dir.readDir do
    if f.fileName.startsWith "blocks" then IO.FS.removeFile f.path
  let parts := (prog.blocks.size + partBlocks - 1) / partBlocks
  let mut names : Array String := #[]
  let mut bytes := 0
  for k in [0:parts] do
    let asm := Spec.Render.blocks prog (k * partBlocks) ((k + 1) * partBlocks) ++ Spec.Render.trailer
    bytes := bytes + asm.utf8ByteSize
    IO.FS.writeFile (dir / s!"blocks_{k}.s") asm
    names := names.push s!"blocks_{k}"
  IO.FS.writeFile (dir / "blocks_table.s") (Spec.Render.table prog ++ Spec.Render.trailer)
  names := names.push "blocks_table"
  stamp s!"rendered {bytes} bytes of assembly in {parts} parts"
  let mut pending := names.toList
  while !pending.isEmpty do
    let batch := pending.take assemblers
    pending := pending.drop assemblers
    let tasks ← batch.mapM fun n => IO.asTask (IO.Process.output {
      cmd := "/usr/bin/clang"
      args := #["-c", "-o", (dir / s!"{n}.o").toString, (dir / s!"{n}.s").toString] })
    for (n, task) in batch.zip tasks do
      match ← IO.wait task with
      | .ok r => if r.exitCode != 0 then return ← fail s!"the assembler failed on {n}.s:\n{r.stderr.take 2000}"
      | .error e => return ← fail s!"the assembler did not start on {n}.s: {e}"
  stamp "assembled the blocks"
  let run (cmd : String) (args : Array String) : IO Bool := do
    let r ← IO.Process.output { cmd, args }
    if r.exitCode != 0 then
      IO.eprintln s!"{cmd} failed:\n{r.stderr.take 4000}"
    return r.exitCode == 0
  if !bare && dol != (dir / "game.dol").toString then
    IO.FS.writeBinFile (dir / "game.dol") (← IO.FS.readBinFile dol)
  if !(← run "/bin/sh" (#["runtime/link.sh"] ++ (if bare then #["--bare"] else #[]) ++ #[out])) then
    return 1
  stamp s!"linked {dir / "game"}"
  return 0
