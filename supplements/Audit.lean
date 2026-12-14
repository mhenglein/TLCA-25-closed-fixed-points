import Lean
import FrontierResearch.CloudPilot25
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `FrontierResearch.CloudPilot25 | throwError "module missing"
  let names := env.header.moduleData[idx.toNat]!.constNames
  for n in names do
    let ax ← collectAxioms n
    IO.println s!"{n} depends on axioms: {ax.toList}"
  IO.println s!"Audited {names.size} declarations in FrontierResearch.CloudPilot25"
