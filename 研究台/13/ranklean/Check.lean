/-
SPDX-License-Identifier: Apache-2.0
Proof audit: declarations, direct proof dependencies and transitive axioms.
-/
import SeedCompression
import Lean

#check @RankRead.first_mass
#check @RankRead.rank_mass
#check @RankRead.rank_reading
#check @RankRead.Law.reproduce
#check @RankRead.Model.Q_best
#check @RankRead.Model.Q_mixture
#check @RankRead.Model.b_formula
#check @RankRead.Model.seed_row
#check @RankRead.Model.seed_ranks
#check @RankRead.Model.fixed_attained
#check @RankRead.Model.Hstar_attained
#check @RankRead.Model.equation_one
#check @RankRead.improve
#check @RankRead.symmetric_values
#check @RankRead.Model.simultaneous_sharp
#check @RankRead.Model.positive_sharp
#check @RankRead.Model.compress_seed
#check @RankRead.Model.Hstar_le_integral
#check @RankRead.Model.optimal_measure

#print axioms RankRead.first_mass
#print axioms RankRead.rank_mass
#print axioms RankRead.rank_reading
#print axioms RankRead.Law.reproduce
#print axioms RankRead.Model.Q_best
#print axioms RankRead.Model.Q_mixture
#print axioms RankRead.Model.b_formula
#print axioms RankRead.Model.seed_row
#print axioms RankRead.Model.seed_ranks
#print axioms RankRead.Model.fixed_attained
#print axioms RankRead.Model.Hstar_attained
#print axioms RankRead.Model.equation_one
#print axioms RankRead.improve
#print axioms RankRead.symmetric_values
#print axioms RankRead.Model.simultaneous_sharp
#print axioms RankRead.Model.positive_sharp
#print axioms RankRead.Model.compress_seed
#print axioms RankRead.Model.Hstar_le_integral
#print axioms RankRead.Model.optimal_measure

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PrefixLayers","FiniteLaw","RankReading","Priority","SortedLayer","Experiment","RankTheorem","SharpRank","Extrema","SeedCompression"]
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
  let ns := "RankRead."
  for (a,b) in [
      ("Law.E_table","Fintype.prod_sum"),
      ("Law.log_score","Real.log_le_sub_one_of_pos"),
      ("row_tilt",ns ++ "Law.log_score"),
      ("rank_reading",ns ++ "row_tilt"),
      ("rank_reading",ns ++ "tilt_normalized"),
      ("subset_mass",ns ++ "transport"),
      ("subset_mass",ns ++ "flat_image"),
      ("first_mass",ns ++ "flat_image"),
      ("rank_mass",ns ++ "card_front"),
      ("rank_mass",ns ++ "subset_mass"),
      ("rank_mass",ns ++ "first_rank_iff"),
      ("uniformList_mass",ns ++ "first_mass"),
      ("Law.reproduce","PrefixLayers.recompose"),
      ("Law.reproduce",ns ++ "uniformList_at"),
      ("Law.top_rep","PrefixLayers.prefix_mass"),
      ("Law.top_optimal","PrefixLayers.prefix_optimal"),
      ("Model.Q_best",ns ++ "Law.top_optimal"),
      ("Model.Q_best",ns ++ "Law.top_attained"),
      ("Model.Q_mixture",ns ++ "Law.top_rep"),
      ("Model.alpha_bend",ns ++ "Law.layer_bend"),
      ("Model.b_formula",ns ++ "Model.alpha_bend"),
      ("Model.b_formula",ns ++ "profile_mass"),
      ("rankLayer_mass",ns ++ "rank_mass"),
      ("Model.M_le_Hstar",ns ++ "Model.represented_legal"),
      ("Model.M_le_Hstar",ns ++ "Model.M_le"),
      ("Model.Hstar_le_seed",ns ++ "Model.Hstar_le"),
      ("rank_independent_of_order",ns ++ "rank_mass"),
      ("Model.seed_row",ns ++ "Law.E_table"),
      ("Model.seed_row",ns ++ "Law.reproduce"),
      ("Model.seed_fair",ns ++ "fair_label"),
      ("Model.seed_marginal",ns ++ "Model.seed_row"),
      ("Model.seed_rank_row",ns ++ "rank_independent_of_order"),
      ("Model.seed_rank_row",ns ++ "Law.E_table"),
      ("Model.seed_ranks",ns ++ "Model.seed_rank_row"),
      ("Model.rank_bound",ns ++ "rank_reading"),
      ("Model.rank_bound",ns ++ "Model.seed_fair"),
      ("Model.rank_bound",ns ++ "Model.seed_ranks"),
      ("Model.rank_bound",ns ++ "Model.seed_marginal"),
      ("Model.rank_bound",ns ++ "Model.Hstar_le_seed"),
      ("Model.rank_bound",ns ++ "Model.M_le_Hstar"),
      ("improve",ns ++ "Law.log_score"),
      ("improve",ns ++ "push_active"),
      ("symmetric_Q",ns ++ "top_uniform"),
      ("symmetric_marginal",ns ++ "fair_label"),
      ("priority_profile",ns ++ "first_rotate"),
      ("priority_cost",ns ++ "priority_profile"),
      ("symmetric_minimal",ns ++ "improve"),
      ("symmetric_minimal",ns ++ "priority_cost"),
      ("symmetric_values",ns ++ "symmetric_minimal"),
      ("symmetric_values",ns ++ "Model.fixed_attained"),
      ("symmetric_values",ns ++ "Model.Hstar_le_seed"),
      ("Model.simultaneous_sharp",ns ++ "symmetric_values"),
      ("Model.simultaneous_sharp",ns ++ "Model.Q_mixture"),
      ("Model.Hstar_attained",ns ++ "Model.feasible_compact"),
      ("Model.Hstar_attained","IsCompact.exists_isMinOn"),
      ("Model.equation_one",ns ++ "Model.rank_bound"),
      ("Model.equation_one",ns ++ "divergence_flat"),
      ("Model.equation_one",ns ++ "divergence_nonneg"),
      ("Model.positive_sharp",ns ++ "Model.active_M"),
      ("Model.positive_sharp",ns ++ "Model.active_Q"),
      ("Model.positive_sharp",ns ++ "Model.rank_bound"),
      ("Model.positive_sharp",ns ++ "symmetric_values"),
      ("Model.positive_sharp",ns ++ "Model.b_formula"),
      ("integral_fibres","MeasureTheory.integral_finsetSum"),
      ("integral_fibres","MeasureTheory.integral_indicator_const"),
      ("Model.compress_seed",ns ++ "integral_fibres"),
      ("Model.compress_seed",ns ++ "event_fibres"),
      ("Model.Hstar_le_integral",ns ++ "Model.compress_seed"),
      ("Model.optimal_measure",ns ++ "Model.Hstar_attained"),
      ("Model.optimal_measure",ns ++ "atomic_mass")] do
    let caller := (ns ++ a).toName
    let callee := b.toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
