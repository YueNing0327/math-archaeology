/-
SPDX-License-Identifier: Apache-2.0
Audit the compiled proof terms (not source-text matches).
-/
import Windows
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Conjectures.CaccettaHaggkvist.CycleExtraction", "Conjectures.FiveFlow.CutDualCurrent", "Conjectures.FiveFlow.ReachableUnitCurrent", "MarkedCycle", "Binary", "Windows"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (caller, callee) in [
      ("MarkedCycle.switch_iff_return", "Conjectures.FiveFlow.CutDualCurrent"),
      ("MarkedCycle.switch_iff_return", "Conjectures.FiveFlow.ReachableUnitCurrent"),
      ("MarkedCycle.marked", "MarkedCycle.switch_iff_return"),
      ("MarkedCycle.marked", "Conjectures.CaccettaHaggkvist.CycleExtraction"),
      ("MarkedCycle.realize", "MarkedCycle.switch_iff_return"),
      ("MarkedCycle.short_flip_iff", "MarkedCycle.marked"),
      ("MarkedCycle.short_flip_iff", "MarkedCycle.realize"),
      ("MarkedCycle.other_iff", "MarkedCycle.difference"),
      ("MarkedCycle.binary_ring", "MarkedCycle.short_flip_iff"),
      ("MarkedCycle.binary_ring", "MarkedCycle.other_iff"),
      ("MarkedCycle.margin_iff", "MarkedCycle.row_div"),
      ("MarkedCycle.margin_iff", "MarkedCycle.col_div"),
      ("MarkedCycle.table_iff", "MarkedCycle.margin_iff"),
      ("MarkedCycle.table_iff", "MarkedCycle.binary_ring"),
      ("MarkedCycle.flip_rectangle", "MarkedCycle.table_iff"),
      ("MarkedCycle.four_test", "MarkedCycle.flip_rectangle"),
      ("MarkedCycle.four_test", "MarkedCycle.rectangle_of_other")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
