import Spec
import Impl

/-! Pinned benchmark driver.

`bench game.dol` recompiles the DOL with `Impl.recompile`, prints the program with
`Spec.Render.program`, links it with the pinned runtime using Apple clang, runs it,
and prints the runtime's report of the final guest state. Any failure exits nonzero. -/

def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

def main (args : List String) : IO UInt32 := do
  let [dol] := args | fail "usage: bench game.dol"
  let some img := Spec.Dol.parse (← IO.FS.readBinFile dol) | fail s!"{dol}: not a valid DOL"
  let asm := Spec.Render.program (Impl.recompile img)
  let dir ← IO.FS.createTempDir
  let exe := (dir / "game").toString
  IO.FS.writeFile (dir / "blocks.s") asm
  let cc ← IO.Process.output {
    cmd := "/usr/bin/clang"
    args := #["-O2", "-o", exe, "runtime/runtime.c", "runtime/dispatch.S", (dir / "blocks.s").toString] }
  if cc.exitCode != 0 then
    IO.FS.removeDirAll dir
    return ← fail s!"clang failed:\n{cc.stderr}"
  let run ← IO.Process.output { cmd := exe, args := #[dol] }
  IO.FS.removeDirAll dir
  if run.exitCode != 0 then
    return ← fail s!"guest run failed ({run.exitCode}):\n{run.stderr}"
  IO.print run.stdout
  return 0
