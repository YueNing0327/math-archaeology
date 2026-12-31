/-
SPDX-License-Identifier: Apache-2.0
Read declarations, axioms and dependencies from the compiled environment.
-/
import SharpGame
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Conjectures.SampleCompression.MaximumFeasibleTableSupport",
    "Obstruction", "Fractional", "Sharp", "Lift", "Transport", "Menu", "Prices", "Dimension", "Tower",
    "Balance", "Refund", "BalancedStep", "SharedTower", "Tickets", "Twenty", "Schedule", "GameData",
    "GameBound", "Root", "SharpGame"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"DECL\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
    let some (.thmInfo th) := e.find? n | continue
    for k in th.value.getUsedConstantsAsSet.toList.map toString |>.mergeSort do
      if k.startsWith "DeskLift." || k.startsWith "DeskSeparation." ||
          k.startsWith "PI8AProofPI8Reduction." || k.startsWith "_private.Root." then
        IO.println s!"REF\t{n}\t{k}"
  IO.println s!"TOTAL\t{entries.size}"
