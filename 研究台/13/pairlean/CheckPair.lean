/-
SPDX-License-Identifier: Apache-2.0
Public types, kernel axioms and direct references in actual proof terms.
-/
import PairObstructions
import PairSharp
import PairProjection
import Lean

#check @PairDefect.pair_bound
#check @PairDefect.budget_bound
#check @PairDefect.square_bound
#check @PairDefect.ledger
#check @PairDefect.equality_iff
#check @PairDefect.square_structure_iff
#check @PairDefect.repeated_divides
#check @PairDefect.representatives
#check @PairDefect.affine_sharp
#check @PairDefect.arithmetic
#check @PairDefect.strict_tall
#check @PairDefect.prefix_bound
#check @PairDefect.projection_bound
#check @PairDefect.missing_fraction

#print axioms PairDefect.pair_bound
#print axioms PairDefect.budget_bound
#print axioms PairDefect.with_replacement
#print axioms PairDefect.square_bound
#print axioms PairDefect.perfect_cap
#print axioms PairDefect.ledger
#print axioms PairDefect.equality_iff
#print axioms PairDefect.square_structure_iff
#print axioms PairDefect.repeated_divides
#print axioms PairDefect.representatives
#print axioms PairDefect.affine_sharp
#print axioms PairDefect.arithmetic
#print axioms PairDefect.strict_tall
#print axioms PairDefect.all_rows
#print axioms PairDefect.curve_support
#print axioms PairDefect.prefix_bound
#print axioms PairDefect.projection_bound
#print axioms PairDefect.missing_fraction

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PairCounts","PairWeights","PairMoment","PairBound","PairSquare","PairLedger","PairRigidity","PairEquality","PairPartitions","PairDesign","PairObstructions","PairSharp","PairCurve","PairFibers","PairMarking","PairProjection"]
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
  let ns := "PairDefect."
  for (a,b) in [
      ("adjusted_sum","feature_sum"),
      ("affine_partitions","joint_eq"),
      ("affine_partitions","orthogonal"),
      ("affine_partitions","same_partition"),
      ("affine_repeated","affine_partitions"),
      ("affine_repeated","coordinate_onto"),
      ("affine_repeated","mem_block"),
      ("affine_repeated","orthogonal"),
      ("affine_sharp","affine_repeated"),
      ("affine_sharp","repeated_mean"),
      ("all_rows","curve_active"),
      ("all_rows","pairTotal_nonneg"),
      ("all_rows","pair_bound"),
      ("alphabet_budget","occupied_le_symbols"),
      ("anchor","block_move"),
      ("anchor","mem_block"),
      ("anchor","self_mem"),
      ("anchor","shared_or_injective"),
      ("arithmetic","alphabet_budget"),
      ("arithmetic","equality_iff"),
      ("augmented","deficit_congr"),
      ("block_move","mem_block"),
      ("budget_bound","budget_diagonal"),
      ("budget_bound","pairTotal_nonneg"),
      ("budget_bound","positive_part"),
      ("budget_bound","with_replacement"),
      ("budget_diagonal","diagonal_eq"),
      ("class_size","count_class"),
      ("class_size","mem_block"),
      ("collisionLoss_eq","defect_count"),
      ("collisionLoss_eq","deficit_joint_self"),
      ("collisionLoss_eq","gram_sum"),
      ("collisionLoss_eq","off_split"),
      ("collisionLoss_nonneg","product_share"),
      ("collision_zero_iff","product_exact"),
      ("collision_zero_iff","product_share"),
      ("collision_zero_iff","vanish"),
      ("corrected","diagonal_nonneg"),
      ("corrected","moment"),
      ("corrected","remainder_nonneg"),
      ("correction_nonneg","remainder_nonneg"),
      ("count_class","joint_eq"),
      ("count_class","mem_block"),
      ("count_class","same_partition"),
      ("curve_support","curve_nonneg"),
      ("curve_support","raw_below"),
      ("curve_support","raw_support"),
      ("defect_count","mass_pos"),
      ("defect_count","reciprocal_sum"),
      ("defect_count","same_block_sum"),
      ("deficit_congr","mem_block"),
      ("deficit_fibers","count_fibers"),
      ("deficit_fibers","occupied_fibers"),
      ("deficit_nonneg","occupied_le_rows"),
      ("diagonal_nonneg","deficit_nonneg"),
      ("direction_count","reciprocal_sum"),
      ("dispersion_nonneg","gap_nonneg"),
      ("energy","defect_count"),
      ("energy","mass_pos"),
      ("equality_iff","active_max"),
      ("equality_iff","mean_eq_total"),
      ("equality_iff","total_equality"),
      ("exact_moment","adjusted_sum"),
      ("exact_moment","collisionLoss_eq"),
      ("exact_moment","spread_eq"),
      ("exact_moment","weight_diag"),
      ("extend_eq","augmented"),
      ("extend_eq","marked_eq"),
      ("extension_sum","deficit_fibers"),
      ("feature_sum","weight_sum"),
      ("fixed_prefix","extend_eq"),
      ("fixed_prefix","in_layer"),
      ("fixed_prefix","marked_constant"),
      ("fixed_prefix","prefix_bound"),
      ("geometric","mass_joint_le"),
      ("geometric","mass_pos"),
      ("injective_mean","injective_deficit"),
      ("ledger","exact_moment"),
      ("marked_constant","marked_eq"),
      ("marked_constant","off_one"),
      ("marked_sum","in_layer"),
      ("marked_sum","marked_constant"),
      ("marked_sum","marking_bijection"),
      ("marking_bijection","source_mem"),
      ("marking_bijection","target_mem"),
      ("mass_fiber","mem_block"),
      ("mass_joint_le","mem_block"),
      ("mass_pos","self_mem"),
      ("missing_fraction","projection_bound"),
      ("missing_fraction","square_curve"),
      ("moment","feature_sum"),
      ("moment","norm_bound"),
      ("moment","ordered_cauchy"),
      ("moment","weight_diag"),
      ("move_two","marked_sum"),
      ("norm_bound","energy"),
      ("norm_bound","gram_sum"),
      ("norm_bound","off_mono"),
      ("norm_bound","off_split"),
      ("norm_bound","overlap"),
      ("occupied_fibers","mass_fiber"),
      ("off_constant","off_one"),
      ("off_one","off_split"),
      ("ordered_cauchy","off_one"),
      ("orthogonal","joint_eq"),
      ("orthogonal","vertical_unique"),
      ("overlap","defect_count"),
      ("overlap","product_share"),
      ("pairTotal_nonneg","deficit_nonneg"),
      ("pair_bound","alphabet_budget"),
      ("pair_bound","budget_bound"),
      ("perfect_cap","injective_mean"),
      ("perfect_cap","square_bound"),
      ("pigeonhole","occupied_le_symbols"),
      ("pigeonhole","off_constant"),
      ("pigeonhole","off_mono"),
      ("prefix_bound","all_rows"),
      ("prefix_bound","count_fibers"),
      ("prefix_bound","extension_sum"),
      ("prefix_bound","sum_curve"),
      ("product_exact","mass_pos"),
      ("product_exact","weight_diag"),
      ("product_share","geometric"),
      ("product_share","mass_pos"),
      ("product_share","weight_diag"),
      ("projection_bound","fixed_prefix"),
      ("projection_bound","move_two"),
      ("reciprocal_sum","mass_pos"),
      ("remainder_nonneg","dispersion_nonneg"),
      ("repeated_mean","repeated_total"),
      ("repeated_mean","square_rows"),
      ("repeated_of_rigid","class_size"),
      ("repeated_of_rigid","reciprocal_sum"),
      ("repeated_of_rigid","separated_of_large"),
      ("repeated_of_rigid","square_block"),
      ("repeated_of_rigid","square_rate"),
      ("repeated_of_rigid","square_rows"),
      ("repeated_total","injective_deficit"),
      ("repeated_total","same_block_sum"),
      ("repeated_total","same_deficit"),
      ("representatives","direction_count"),
      ("same_block_sum","self_mem"),
      ("same_deficit","joint_eq"),
      ("same_deficit","mem_block"),
      ("same_deficit","same_partition"),
      ("same_partition","mem_block"),
      ("separated_of_large","anchor"),
      ("separated_of_large","shared_block"),
      ("shared_block","joint_eq"),
      ("shared_block","mem_block"),
      ("shared_or_injective","block_move"),
      ("shared_or_injective","joint_eq"),
      ("shared_or_injective","mem_block"),
      ("shared_or_injective","self_mem"),
      ("shared_or_injective","shared_block"),
      ("spread_eq","off_constant"),
      ("spread_zero_iff","uniform_load"),
      ("spread_zero_iff","uniform_mean"),
      ("spread_zero_iff","vanish"),
      ("square_bound","pair_bound"),
      ("square_bound","square_reduce"),
      ("square_bound","square_rows"),
      ("square_curve","square_reduce"),
      ("square_equality_iff","active_max"),
      ("square_equality_iff","alphabet_budget"),
      ("square_equality_iff","equality_iff"),
      ("square_equality_iff","square_reduce"),
      ("square_equality_iff","square_rows"),
      ("square_rate","square_block"),
      ("square_structure_iff","repeated_mean"),
      ("square_structure_iff","repeated_of_rigid"),
      ("square_structure_iff","square_equality_iff"),
      ("strict_tall","alphabet_budget"),
      ("strict_tall","class_size"),
      ("strict_tall","equality_iff"),
      ("strict_tall","mem_block"),
      ("strict_tall","pair_bound"),
      ("strict_tall","pigeonhole"),
      ("strict_tall","separated_of_large"),
      ("sum_curve","curve_support"),
      ("total_equality","budget_diagonal"),
      ("total_equality","collisionLoss_nonneg"),
      ("total_equality","collision_zero_iff"),
      ("total_equality","correction_nonneg"),
      ("total_equality","ledger"),
      ("total_equality","spread_nonneg"),
      ("total_equality","spread_zero_iff"),
      ("total_equality","three_zero"),
      ("total_equality","uniform_of_correction"),
      ("total_equality","uniform_totals"),
      ("uniform_mean","adjusted_sum"),
      ("uniform_mean","uniform_totals"),
      ("uniform_of_correction","dispersion_nonneg"),
      ("uniform_of_correction","gap_nonneg"),
      ("uniform_of_correction","mass_pos"),
      ("uniform_of_correction","remainder_nonneg"),
      ("uniform_of_correction","root_gap"),
      ("uniform_of_correction","vanish"),
      ("uniform_totals","diagonal_eq"),
      ("uniform_totals","reciprocal_sum"),
      ("weight_sum","mass_pos"),
      ("weight_sum","reciprocal_sum"),
      ("weight_sum","same_block_sum"),
      ("weight_sum","tangent_identity"),
      ("with_replacement","corrected"),
      ("with_replacement","diagonal_nonneg"),
      ("with_replacement","remainder_nonneg")] do
    let caller := (ns ++ a).toName
    let callee := (ns ++ b).toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    let some (.thmInfo _) := env.find? callee | throwError "not a theorem: {callee}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
