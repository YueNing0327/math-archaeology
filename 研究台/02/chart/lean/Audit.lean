/-
SPDX-License-Identifier: Apache-2.0
Audit the compiled proof terms (not source-text matches).
-/
import Descent
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Conjectures.Liuxiv.PairChart",
    "Conjectures.LanglandsBridges.DanusPairedNilpotentChart",
    "Chart",
    "Anchor",
    "Cuts",
    "Noisy",
    "Descent"]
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
      ("DeskChart.anchor_iff","DeskChart.readout_iff_smul"),
      ("DeskChart.bridges_to_liuxiv","Conjectures.LanglandsBridges.DanusPairedNilpotentChart"),
      ("DeskChart.bridges_to_liuxiv","DeskChart.unique_of_global"),
      ("DeskChart.combination_any","DeskChart.all_combinations"),
      ("DeskChart.combination_any","DeskChart.anchor_iff"),
      ("DeskChart.exact_threshold","DeskChart.find_cut"),
      ("DeskChart.exact_threshold","DeskChart.realize_cut"),
      ("DeskChart.find_cut","DeskChart.along_zero"),
      ("DeskChart.find_cut","DeskChart.readout_iff_smul"),
      ("DeskChart.liuxiv_to_bridges","Conjectures.Liuxiv.PairChart"),
      ("DeskChart.liuxiv_to_bridges","DeskChart.global_of_unique"),
      ("DeskChart.liuxiv_to_bridges","DeskChart.lands"),
      ("DeskChart.noisy_any","DeskChart.combination_any"),
      ("DeskChart.noisy_any","DeskChart.confusion"),
      ("DeskChart.noisy_any","DeskChart.weighted_exact"),
      ("DeskChart.noisy_exact","DeskChart.confusion"),
      ("DeskChart.noisy_exact","DeskChart.noisy_labels"),
      ("DeskChart.one_entry","DeskChart.chart_pair"),
      ("DeskChart.one_entry","DeskChart.parameter_pair"),
      ("DeskChart.one_entry_iff","DeskChart.one_entry"),
      ("DeskChart.parameter_pair","DeskChart.bridges_to_liuxiv"),
      ("DeskChart.parameter_pair","DeskChart.liuxiv_to_bridges"),
      ("DeskChart.readout_iff_smul","DeskChart.line_of_det"),
      ("DeskChart.readout_iff_smul","DeskChart.one_entry_iff"),
      ("DeskChart.realize_cut","DeskChart.axes_test"),
      ("DeskChart.weighted_exact","DeskChart.exact_threshold"),
      ("DeskChart.weighted_exact","DeskChart.read_lift"),
      ("DeskChart.weighted_exact","DeskChart.realize_cut")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
