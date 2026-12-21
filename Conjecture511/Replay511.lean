import Lean
import Lean.Replay

/-!
Recheck an .olean file against just its declared imports.
Usage: lean --run Replay511.lean FILE.olean THEOREM [THEOREM ...]
This script is a verification tool only. No theorem file imports it.
-/
open Lean

def main (args : List String) : IO Unit := do
  let file :: target :: rest := args
    | throw <| IO.userError "Expected an .olean path and at least one theorem name."
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData file
  let env ← importModules data.imports {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      -- Compilation produces auxiliary implementations that the kernel does not use.
      skipped := skipped + 1
      continue
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let checked ← env.replay decls
  for s in target :: rest do
    let name := s.toName
    if env.contains name then
      throw <| IO.userError s!"Already imported {name}"
    let some (.thmInfo _) := checked.find? name
      | throw <| IO.userError s!"Missing theorem {name}"
    IO.println s!"Kernel replay passed for {name}"
  IO.println s!"Replayed {decls.size} declarations from {System.FilePath.mk file |>.fileName.getD file}. Skipped {skipped} compiler helpers."

