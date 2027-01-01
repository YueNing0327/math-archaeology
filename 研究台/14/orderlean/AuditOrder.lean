/-
SPDX-License-Identifier: Apache-2.0
Read the declarations, theorem bodies and axiom sets from compiled modules.
-/
import OrderCanonical
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let mods := ["OrderScalars","OrderProjection","OrderPanels","OrderShape",
    "OrderTournament","OrderEntropy","OrderCost","OrderLaw","OrderForced",
    "EmpiricalFive","OrderUniform","OrderCanonical"]
  let mut found := #[]
  for (n, v) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let m := e.header.moduleNames[idx.toNat]!.toString
    if mods.contains m then found := found.push (n, m, v)
  for (n, m, v) in found.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"DECL\t{m}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
    let .thmInfo th := v | continue
    for dst in th.value.getUsedConstantsAsSet.toList.map toString |>.mergeSort do
      if dst.startsWith "OrderRigidity." then IO.println s!"USES\t{n}\t{dst}"
  IO.println s!"TOTAL\t{found.size}"
