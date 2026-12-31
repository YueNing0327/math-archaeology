/-
SPDX-License-Identifier: Apache-2.0
Check theorem types, transitive axioms and direct proof-term dependencies.
-/
import FlowTriangles
import Lean

#check @RectangleTransfer.Flow.weighted
#check @RectangleTransfer.Flow.scaled
#check @RectangleTransfer.Flow.transfer
#check @RectangleTransfer.Flow.triangles
#print axioms RectangleTransfer.Flow.transport_plan
#print axioms RectangleTransfer.Flow.estimate
#print axioms RectangleTransfer.Flow.weighted
#print axioms RectangleTransfer.Flow.scaled
#print axioms RectangleTransfer.Flow.transfer
#print axioms RectangleTransfer.Flow.Face.length_cycle
#print axioms RectangleTransfer.Flow.of_area
#print axioms RectangleTransfer.Flow.triangles

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["ThresholdChain","BalancedLaws","FlowData","FlowTransport","FlowEstimate",
    "FlowTransfer","FlowTriangles"]
  let mut items := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if modules.contains mod then items := items.push (n, mod)
  for (n, mod) in items.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for x in axs do
      unless ["Classical.choice","propext","Quot.sound"].contains x.toString do
        throwError "nonstandard axiom used by {n}: {x}"
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{items.size}"
  let ns := "RectangleTransfer.Flow."
  for (a,b) in [
      ("row_mass","legal_sum"),
      ("col_mass","legal_sum"),
      ("signed_rows","signed_rows._simp_1_2"),
      ("signed_rows._simp_1_2","row_mass"),
      ("signed_cols","signed_cols._simp_1_2"),
      ("signed_cols._simp_1_2","col_mass"),
      ("distance_eq","legal_sum"),
      ("expectation_signed","legal_sum"),
      ("balanced","split_mass"),
      ("ship_in","balanced"),
      ("ship_out","balanced"),
      ("transport_boundary","ship_in"),
      ("transport_boundary","ship_out"),
      ("transport_length","ship_abs"),
      ("transport_length","surplus_eq"),
      ("transport_plan","signed_cols"),
      ("transport_plan","signed_rows"),
      ("transport_plan","transport_boundary"),
      ("transport_plan","transport_inside"),
      ("transport_plan","transport_length"),
      ("transport_plan","distance_eq"),
      ("estimate","by_parts"),
      ("estimate","sum_charge"),
      ("estimate","centered"),
      ("estimate","Local.on_pair"),
      ("repair","Inside.subtract"),
      ("repair","estimate"),
      ("repair","charge_sub"),
      ("rebate","sum_charge"),
      ("weighted","transport_plan"),
      ("weighted","aggregate_of_inside"),
      ("weighted","repair"),
      ("weighted","rebate"),
      ("weighted","expectation_signed"),
      ("uniform_to_weighted","constant_charge"),
      ("scaled","weighted"),
      ("scaled","uniform_to_weighted"),
      ("transfer","scaled"),
      ("transfer","distance_le_one"),
      ("Face.length_cycle","Face.unsigned"),
      ("collected_inside","Face.legal"),
      ("collected_closed","Face.closed"),
      ("collected_price","aggregate_length"),
      ("collected_price","length_smul"),
      ("collected_price","Face.length_cycle"),
      ("collected_cost","collected_price"),
      ("of_area","collected_inside"),
      ("of_area","collected_closed"),
      ("of_area","collected_sum"),
      ("of_area","collected_cost"),
      ("triangles","of_area"),
      ("triangles","transfer")] do
    let caller := (ns ++ a).toName
    let callee := (ns ++ b).toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
