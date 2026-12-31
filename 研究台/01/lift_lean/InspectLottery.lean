/-
SPDX-License-Identifier: Apache-2.0
Inspect the last budget layer in the rebuilt environment.
-/
import Lottery
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    if e.header.moduleNames[idx.toNat]! == `Lottery then entries := entries.push n
  for n in entries.qsort (fun a b => a.toString < b.toString) do
    let axs ← collectAxioms n
    IO.println s!"DECL\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
    let some (.thmInfo th) := e.find? n | continue
    for k in th.value.getUsedConstantsAsSet.toList.map toString |>.mergeSort do
      if k.startsWith "DeskLift." then IO.println s!"REF\t{n}\t{k}"
  IO.println s!"TOTAL\t{entries.size}"
