/-
SPDX-License-Identifier: Apache-2.0
Proof audit: declarations, direct proof dependencies and transitive axioms.
-/
import GuessCertificate
import Lean

#check @PrefixLayers.uniform_law
#check @PrefixLayers.recompose
#check @PrefixLayers.prefix_mass
#check @PrefixLayers.weights_probability
#check @PrefixLayers.prefix_optimal
#check @PrefixLayers.concave_bound
#check @PrefixLayers.perspective_concave
#check @PrefixLayers.perspective_bound
#check @PrefixLayers.discovery_concave
#check @PrefixLayers.discovery_bound
#check @PrefixLayers.support_iff
#check @PrefixLayers.discovery_floor_iff

#print axioms PrefixLayers.uniform_law
#print axioms PrefixLayers.recompose
#print axioms PrefixLayers.prefix_mass
#print axioms PrefixLayers.weights_probability
#print axioms PrefixLayers.prefix_optimal
#print axioms PrefixLayers.concave_bound
#print axioms PrefixLayers.perspective_concave
#print axioms PrefixLayers.perspective_bound
#print axioms PrefixLayers.discovery_concave
#print axioms PrefixLayers.discovery_bound
#print axioms PrefixLayers.support_iff
#print axioms PrefixLayers.discovery_floor_iff

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PrefixLayers", "Discovery", "GuessCertificate"]
  let mut items := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if modules.contains mod then items := items.push (n, mod)
  for (n, mod) in items.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for x in axs do
      unless ["Classical.choice","propext","Quot.sound"].contains x.toString do
        throwError "non-standard dependency of {n}: {x}"
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{items.size}"
  let ns := "PrefixLayers."
  for (a,b) in [
      ("recompose","Finset.sum_range_sub'"),
      ("prefix_mass",ns ++ "recompose"),
      ("prefix_mass",ns ++ "uniform_prefix"),
      ("weights_probability",ns ++ "prefix_mass"),
      ("prefix_optimal",ns ++ "prefix_mass"),
      ("prefix_optimal",ns ++ "recompose"),
      ("concave_bound",ns ++ "recompose"),
      ("concave_bound",ns ++ "weights_probability"),
      ("concave_bound",ns ++ "uniform_read"),
      ("concave_bound","ConcaveOn.le_map_sum"),
      ("perspective_bound",ns ++ "perspective_concave"),
      ("perspective_bound",ns ++ "concave_bound"),
      ("perspective_bound",ns ++ "perspective_uniform"),
      ("response_concave","convexOn_exp"),
      ("response_monotone","Real.exp_le_exp"),
      ("discovery_concave",ns ++ "perspective_concave"),
      ("discovery_bound",ns ++ "perspective_bound"),
      ("support_iff",ns ++ "uniform_law"),
      ("support_iff",ns ++ "uniform_prefix"),
      ("support_iff",ns ++ "concave_bound"),
      ("support_iff",ns ++ "prefix_mass"),
      ("discovery_floor_iff",ns ++ "support_iff"),
      ("discovery_floor_iff",ns ++ "discovery_concave"),
      ("discovery_floor_iff",ns ++ "perspective_uniform")] do
    let caller := (ns ++ a).toName
    let callee := b.toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
