import Spec
import Impl

/-! Editable. `recomp game.dol outdir`: recompile a DOL, report how much of its text
was translated, link the result with the runtime in `outdir`, and run it. -/

def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

def stamp (t0 : Nat) (what : String) : IO Unit := do
  let t ← IO.monoMsNow
  IO.eprintln s!"[{t - t0} ms] {what}"

def main (args : List String) : IO UInt32 := do
  let [dol, out] := args | fail "usage: recomp game.dol outdir"
  let t0 ← IO.monoMsNow
  let some img := Spec.Dol.parse (← IO.FS.readBinFile dol) | fail s!"{dol}: not a valid DOL"
  let pcs := Impl.textPCs img
  let missing := pcs.filter fun pc =>
    match img.fetch pc with
    | some w => (Impl.translate w).isNone
    | none => true
  IO.eprintln s!"text words: {pcs.length}, untranslated: {missing.length}"
  stamp t0 "coverage"
  let prog := Impl.recompile img
  IO.eprintln s!"blocks: {prog.blocks.size}"
  stamp t0 "recompile"
  let asm := Spec.Render.program prog
  IO.FS.createDirAll out
  let asmPath := (System.FilePath.mk out / "blocks.s").toString
  IO.FS.writeFile asmPath asm
  stamp t0 s!"render ({asm.length} bytes)"
  let exe := (System.FilePath.mk out / "game").toString
  let objPath := (System.FilePath.mk out / "blocks.o").toString
  let asmb ← IO.Process.output { cmd := "/usr/bin/clang", args := #["-c", "-o", objPath, asmPath] }
  if asmb.exitCode != 0 then
    return ← fail s!"assembler failed:\n{asmb.stderr.take 4000}"
  stamp t0 "assemble"
  -- The game host (host/host.c) acts as the guest's environment; see that file.
  let cc ← IO.Process.output {
    cmd := "/usr/bin/clang"
    args := #["-O2", "-o", exe, "host/host.c", "runtime/dispatch.S", objPath] }
  if cc.exitCode != 0 then
    return ← fail s!"clang failed:\n{cc.stderr.take 4000}"
  stamp t0 "link"
  let run ← IO.Process.output { cmd := exe, args := #[dol] }
  stamp t0 s!"run (exit {run.exitCode})"
  IO.print run.stdout
  IO.eprint run.stderr
  return 0
