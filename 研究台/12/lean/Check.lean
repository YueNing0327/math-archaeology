/-
SPDX-License-Identifier: Apache-2.0
Check public types, actual axiom sets, and selected proof-term dependencies.
-/
import ProductExpectation
import Lean

#check @RectangleTransfer.product_bound
#check @RectangleTransfer.product_uniform
#check @RectangleTransfer.product_max
#print axioms RectangleTransfer.layers
#print axioms RectangleTransfer.rectangle
#print axioms RectangleTransfer.rectangle_test
#print axioms RectangleTransfer.product_bound
#print axioms RectangleTransfer.product_uniform
#print axioms RectangleTransfer.product_max

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["ThresholdChain", "BalancedLaws", "ProductExpectation"]
  let mut items := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if modules.contains mod then items := items.push (n, mod)
  for (n, mod) in items.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for x in axs do
      unless ["Classical.choice","propext","Quot.sound"].contains x.toString do
        throwError "non-standard axiom used by {n}: {x}"
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{items.size}"
  let ns := "RectangleTransfer."
  for (a,b) in [
      ("layers_nonneg","peel_pointwise"),
      ("layers","layers_nonneg"),
      ("center","constant_left"),
      ("center","constant_right"),
      ("rectangle","center"),
      ("rectangle","expectation_bound"),
      ("rectangle","half_bit"),
      ("cut_jump","bit_jump"),
      ("cut_jump","delta_product"),
      ("rectangle_test","rectangle"),
      ("rectangle_test","cut_jump"),
      ("one_axis","rectangle_test"),
      ("one_axis","layers"),
      ("one_axis","delta_product"),
      ("product_bound","one_axis"),
      ("product_bound","layers"),
      ("product_bound","delta_product"),
      ("product_uniform","product_bound"),
      ("product_max","product_uniform")] do
    let caller := (ns ++ a).toName
    let callee := (ns ++ b).toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
