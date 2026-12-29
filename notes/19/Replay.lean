import Lean

/-!
Recheck all declarations in ErdosNotes.P19 and its submodules with the
Lean kernel. Build the starting environment from exactly the external
imports, and give the project constants to Lean's standard replay API.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let target := `ErdosNotes.P19
  let source ← importModules #[{module := target}] {}
  let mut modules : Array Name := #[]
  let mut background : Array Import := #[]
  let mut own : Std.HashMap Name ConstantInfo := {}
  for m in source.header.moduleNames, data in source.header.moduleData do
    unless target.isPrefixOf m do continue
    modules := modules.push m
    for dep in data.imports do
      unless target.isPrefixOf dep.module || background.any (·.module == dep.module) do
        background := background.push dep
    for decl in data.constants do
      if let .axiomInfo _ := decl then
        throw (IO.userError s!"Unexpected axiom {decl.name}")
      own := own.insert decl.name decl
  if modules.isEmpty || own.isEmpty then
    throw (IO.userError "No project declarations were loaded")
  let base ← importModules background {}
  for m in base.header.moduleNames do
    if target.isPrefixOf m then
      throw (IO.userError s!"Project import {m} present before replay")
  for (name, _) in own do
    if (base.toKernelEnv.find? name).isSome then
      throw (IO.userError s!"Declaration already present before replay: {name}")
  IO.println s!"Replaying {own.size} declarations from {modules.size} modules"
  let checked ← base.toKernelEnv.replay own
  for (name, decl) in own do
    let some result := checked.find? name |
      throw (IO.userError s!"Missing declaration {name}")
    unless result.type == decl.type do
      throw (IO.userError s!"Type mismatch for {name}")
  IO.println "Kernel replay passed."
