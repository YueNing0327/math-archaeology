/-
SPDX-License-Identifier: Apache-2.0
Audit the compiled proof terms (not source-text matches).
-/
import TwoRays
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Conjectures.AiFoundations.ReluConeActive", "Conjectures.AiFoundations.ReluConeInactive", "Conjectures.AiFoundations.ReluSortedSectorTransfer", "Conjectures.AiFoundations.ReluBiasRemoval", "Conjectures.ReluMaxWidth.BiasRemoval", "Conjectures.ReluMaxWidth.FirstLayerQuadratic", "Conjectures.ReluMaxWidth.SecondLayerLinear", "Conjectures.ReluMaxWidth.SecondLayerSaturation", "Asymptotic", "Cone", "TwoRays"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (caller,callee) in [
    ("Homogeneous.relu_sum","Conjectures.AiFoundations.ReluConeActive"),
    ("Homogeneous.relu_sum","Conjectures.AiFoundations.ReluConeInactive"),
    ("Homogeneous.sorted_iff","Conjectures.AiFoundations.ReluSortedSectorTransfer"),
    ("Homogeneous.old_ai","Conjectures.AiFoundations.ReluBiasRemoval"),
    ("Homogeneous.old_width","Conjectures.ReluMaxWidth.BiasRemoval"),
    ("Homogeneous.width","Conjectures.ReluMaxWidth.FirstLayerQuadratic"),
    ("Homogeneous.width","Conjectures.ReluMaxWidth.SecondLayerLinear"),
    ("Homogeneous.width","Conjectures.ReluMaxWidth.SecondLayerSaturation"),
    ("Homogeneous.perturbation","Homogeneous.activate_bound"),
    ("Homogeneous.perturbation","Homogeneous.dot_bound"),
    ("Homogeneous.sandwich","Homogeneous.main_scale"),
    ("Homogeneous.sandwich","Homogeneous.perturbation"),
    ("Homogeneous.ray_forces","Homogeneous.sandwich"),
    ("Homogeneous.linear_failure","Homogeneous.sandwich"),
    ("Homogeneous.fits_of_main","Homogeneous.perturbation"),
    ("Homogeneous.main_iff_rays","Homogeneous.ray_forces"),
    ("Homogeneous.main_iff_rays","Homogeneous.rays_of_fits"),
    ("Homogeneous.main_iff_bounded","Homogeneous.main_iff_rays"),
    ("Homogeneous.sorted_iff","Homogeneous.ray_forces"),
    ("Homogeneous.sorted_width","Homogeneous.sorted_iff"),
    ("Homogeneous.sorted_width","Homogeneous.width"),
    ("Homogeneous.obstruct","Homogeneous.width"),
    ("Homogeneous.obstruct","Homogeneous.linear_failure"),
    ("Homogeneous.layer_sum","Homogeneous.relu_sum"),
    ("Homogeneous.Cell.lift_sum","Homogeneous.layer_sum"),
    ("Homogeneous.Cell.envelope","Homogeneous.Cell.lift_sum"),
    ("Homogeneous.Fan.envelope","Homogeneous.Cell.envelope"),
    ("Homogeneous.Fan.fit","Homogeneous.Fan.envelope"),
    ("Homogeneous.Fan.sorted_width","Homogeneous.Fan.envelope"),
    ("Homogeneous.Fan.sorted_width","Homogeneous.sorted_width"),
    ("Homogeneous.PairTest.bound","Homogeneous.balanced_le"),
    ("Homogeneous.Supports.sound","Homogeneous.PairTest.bound"),
    ("Homogeneous.Supports.sound","Homogeneous.Cell.lift_sum"),
    ("Homogeneous.box_test","Homogeneous.Supports.sound"),
    ("Homogeneous.finite_ray","Homogeneous.sandwich")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
