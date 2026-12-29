import Lean
import ErdosNotes

/-!
Run after a source build. Check the transitive axiom dependencies of the
theorems in the imported project modules, including generated certificates.
-/

open Lean

set_option maxHeartbeats 18000000
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless #[`ErdosNotes, `Erdos959, `Erdos1011, `Erdos1085, `Erdos1183].contains mod.getRoot do continue
    modules := modules + 1
    for decl in data.constants do
      unless decl.isTheorem do continue
      total := total + 1
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{decl.name} uses unexpected axiom {ax}"
  if total == 0 then throwError "No project theorems found"
  logInfo m!"Checked {total} theorem declarations across {modules} project modules."
