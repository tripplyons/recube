import Impl
import Spec.Render

/-! `recomp [--bare] game.dol outdir`: recompile a DOL and link it with the runtime.

It writes `outdir/blocks.s`, the recompiled blocks as assembly, and `outdir/game`, a
native executable that runs them. `outdir/game game.dol` loads the same DOL into guest
memory and starts the guest. By default the executable contains the game host
(`runtime/host.c`). With `--bare` it has no environment and prints the final guest state
when the guest stops (`runtime/bare.c`); the benchmarks use this form.

Run it from the repository root, because it reads the runtime sources from `runtime/`. -/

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
  let asm := Spec.Render.program prog
  let dir := System.FilePath.mk out
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "blocks.s") asm
  stamp s!"rendered {asm.length} bytes of assembly"
  let frontEnd := if bare then "runtime/bare.c" else "runtime/host.c"
  let cc ← IO.Process.output {
    cmd := "/usr/bin/clang"
    args := #["-O2", "-o", (dir / "game").toString, "runtime/guest.c", frontEnd,
      "runtime/dispatch.S", (dir / "blocks.s").toString] }
  if cc.exitCode != 0 then
    return ← fail s!"clang failed:\n{cc.stderr.take 4000}"
  stamp s!"linked {dir / "game"}"
  return 0
