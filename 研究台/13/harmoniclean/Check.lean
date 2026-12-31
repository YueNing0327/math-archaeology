/-
SPDX-License-Identifier: Apache-2.0
Proof audit: declarations, direct proof dependencies and transitive axioms.
-/
import Parameter
import Lean

#check @RankRead.Model.equation_three
#check @RankRead.Model.F_le_M
#check @RankRead.Model.common_of_zero
#check @RankRead.hitAt_mean
#check @HarmonicMenu.first_hit_harmonic
#check @RankRead.Model.first_hit_order
#check @RankRead.Model.finite_bound
#check @HarmonicMenu.summable_iff
#check @HarmonicMenu.countable_gibbs
#check @RankRead.Model.harmonic_strict
#check @HarmonicMenu.cm_term
#check @HarmonicMenu.invert
#check @HarmonicMenu.profile_sizes
#check @RankRead.Model.uniform_optimal
#check @HarmonicMenu.finite_realization
#check @HarmonicMenu.rankLayer_cost
#check @HarmonicMenu.rankLayer_mean
#check @HarmonicMenu.uniform_cost
#check @HarmonicMenu.calibrate
#check @HarmonicMenu.exact_approximation
#check @HarmonicMenu.harmonic_envelope
#check @HarmonicMenu.unattainable
#check @HarmonicMenu.mean_strictAnti
#check @HarmonicMenu.unique_parameter
#check @HarmonicMenu.optimized_entropy

#print axioms RankRead.Model.equation_three
#print axioms RankRead.Model.F_le_M
#print axioms RankRead.Model.common_of_zero
#print axioms RankRead.hitAt_mean
#print axioms HarmonicMenu.first_hit_harmonic
#print axioms RankRead.Model.first_hit_order
#print axioms RankRead.Model.finite_bound
#print axioms HarmonicMenu.summable_iff
#print axioms HarmonicMenu.countable_gibbs
#print axioms RankRead.Model.harmonic_strict
#print axioms HarmonicMenu.cm_term
#print axioms HarmonicMenu.invert
#print axioms HarmonicMenu.profile_sizes
#print axioms RankRead.Model.uniform_optimal
#print axioms HarmonicMenu.finite_realization
#print axioms HarmonicMenu.rankLayer_cost
#print axioms HarmonicMenu.rankLayer_mean
#print axioms HarmonicMenu.uniform_cost
#print axioms HarmonicMenu.calibrate
#print axioms HarmonicMenu.exact_approximation
#print axioms HarmonicMenu.harmonic_envelope
#print axioms HarmonicMenu.unattainable
#print axioms HarmonicMenu.mean_strictAnti
#print axioms HarmonicMenu.unique_parameter
#print axioms HarmonicMenu.optimized_entropy

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PrefixLayers","FiniteLaw","RankReading","Priority","SortedLayer","Experiment","RankTheorem","SharpRank","Extrema","Fractional","HarmonicMean","HitCost","Partition","GibbsUpper","CompleteDifferences","FiniteInverse","SymmetricPrice","RankMoments","Calibration","Envelope","CountableGibbs","Parameter"]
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
  for (a,b) in [
      ("RankRead.log_list","RankRead.Law.log_score"),
      ("RankRead.Model.charge_le_info","RankRead.log_list"),
      ("RankRead.Model.conditional_info_le","RankRead.Law.log_score"),
      ("RankRead.Model.conditional_info_le","RankRead.Model.conditional_identity"),
      ("RankRead.Model.charge_optimal","IsCompact.exists_isMaxOn"),
      ("RankRead.Model.equation_three","RankRead.Model.charge_optimal"),
      ("RankRead.Model.equation_three","RankRead.Model.charge_le_info"),
      ("RankRead.Model.equation_three","RankRead.Model.conditional_info_le"),
      ("RankRead.Model.common_of_zero","RankRead.Model.equation_three"),
      ("HarmonicMenu.first_hit_harmonic","Real.hasSum_pow_div_log_of_abs_lt_one"),
      ("RankRead.event_table","Fintype.prod_sum"),
      ("RankRead.hitAt_eq","RankRead.event_table"),
      ("RankRead.hitAt_mean","RankRead.hitAt_eq"),
      ("RankRead.hitAt_mean","HarmonicMenu.first_hit_harmonic"),
      ("HarmonicMenu.value_zero","HarmonicMenu.first_hit_harmonic"),
      ("RankRead.Model.trial_mean","HarmonicMenu.value_step"),
      ("RankRead.Model.next_label","RankRead.Model.trial_mean"),
      ("RankRead.Model.next_label","HarmonicMenu.value_lt_next"),
      ("RankRead.Model.first_hit_order","RankRead.Model.place"),
      ("RankRead.Model.first_hit_order","HarmonicMenu.value_zero"),
      ("RankRead.Model.finite_bound","RankRead.Model.first_hit_order"),
      ("RankRead.Model.finite_bound","RankRead.Model.equation_three"),
      ("RankRead.Model.finite_bound","HarmonicMenu.gibbs"),
      ("HarmonicMenu.gibbs","RankRead.Law.log_score"),
      ("RankRead.Model.harmonic_strict","RankRead.Model.finite_bound"),
      ("RankRead.Model.harmonic_strict","HarmonicMenu.finite_strict"),
      ("HarmonicMenu.summable_iff","HarmonicMenu.summable_term"),
      ("HarmonicMenu.summable_iff","HarmonicMenu.slow_large"),
      ("HarmonicMenu.uniform_partition","IsCompact.elim_directed_cover"),
      ("HarmonicMenu.uniform_partition","HarmonicMenu.partition_limit"),
      ("HarmonicMenu.CM.mul","HarmonicMenu.gap_diff"),
      ("HarmonicMenu.CM.pow","HarmonicMenu.CM.mul"),
      ("HarmonicMenu.cm_affine","HarmonicMenu.recip_gap"),
      ("HarmonicMenu.cm_term","HarmonicMenu.cm_affine"),
      ("HarmonicMenu.cm_term","HarmonicMenu.CM.pow"),
      ("HarmonicMenu.cm_term","Real.tendsto_one_add_div_pow_exp"),
      ("HarmonicMenu.cm_term","HarmonicMenu.gap_limit"),
      ("HarmonicMenu.weightCM","HarmonicMenu.cm_term"),
      ("HarmonicMenu.invert","HarmonicMenu.newton"),
      ("HarmonicMenu.profile_inverse","HarmonicMenu.invert"),
      ("HarmonicMenu.raw_total","HarmonicMenu.invert"),
      ("HarmonicMenu.profile_sizes","HarmonicMenu.profile_inverse"),
      ("HarmonicMenu.sizes","HarmonicMenu.weightCM"),
      ("RankRead.Model.uniform_optimal","RankRead.Model.relative_hit_one"),
      ("RankRead.Model.uniform_optimal","RankRead.Model.equation_three"),
      ("HarmonicMenu.family_F","RankRead.Model.uniform_optimal"),
      ("HarmonicMenu.family_M","RankRead.symmetric_values"),
      ("HarmonicMenu.finite_realization","HarmonicMenu.family_M"),
      ("HarmonicMenu.finite_realization","HarmonicMenu.profile_sizes"),
      ("HarmonicMenu.finite_realization","HarmonicMenu.thermal_entropy"),
      ("HarmonicMenu.rankLayer_cost","HarmonicMenu.conv_harmonic"),
      ("HarmonicMenu.rankLayer_mean","HarmonicMenu.conv_mean"),
      ("HarmonicMenu.correction","HarmonicMenu.rankLayer_cost"),
      ("HarmonicMenu.cost_bridge","HarmonicMenu.correction"),
      ("HarmonicMenu.cost_bridge","HarmonicMenu.rankLayer_mean"),
      ("HarmonicMenu.uniform_cost","HarmonicMenu.cost_bridge"),
      ("HarmonicMenu.uniform_cost","HarmonicMenu.rank_control"),
      ("HarmonicMenu.calibrate","intermediate_value_Icc'"),
      ("HarmonicMenu.calibrate","HarmonicMenu.budget_continuous"),
      ("HarmonicMenu.calibrate","HarmonicMenu.budget_small"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.uniform_partition"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.uniform_cost"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.calibrate"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.family_M"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.profile_sizes"),
      ("HarmonicMenu.exact_approximation","HarmonicMenu.thermal_entropy"),
      ("HarmonicMenu.exact_approximation","RankRead.Model.harmonic_strict"),
      ("HarmonicMenu.harmonic_envelope","HarmonicMenu.approach"),
      ("HarmonicMenu.harmonic_envelope","HarmonicMenu.attainable_le"),
      ("HarmonicMenu.approach","HarmonicMenu.exact_approximation"),
      ("HarmonicMenu.approach","HarmonicMenu.zero_attainable"),
      ("HarmonicMenu.unattainable","RankRead.Model.harmonic_strict"),
      ("HarmonicMenu.countable_gibbs","HarmonicMenu.cell_gap"),
      ("HarmonicMenu.countable_gibbs","HarmonicMenu.cell_chain"),
      ("HarmonicMenu.cell_gap","Real.log_lt_sub_one_of_pos"),
      ("HarmonicMenu.mean_strictAnti","HarmonicMenu.countable_gibbs"),
      ("HarmonicMenu.mean_strictAnti","HarmonicMenu.W_injective"),
      ("HarmonicMenu.mean_continuous","continuousOn_tsum"),
      ("HarmonicMenu.unique_parameter","HarmonicMenu.mean_strictAnti"),
      ("HarmonicMenu.unique_parameter","HarmonicMenu.mean_continuous"),
      ("HarmonicMenu.unique_parameter","HarmonicMenu.mean_large"),
      ("HarmonicMenu.unique_parameter","HarmonicMenu.mean_small"),
      ("HarmonicMenu.optimized_entropy","HarmonicMenu.countable_gibbs")] do
    let caller := a.toName
    let callee := b.toName
    let some th := env.find? caller | throwError "missing declaration: {caller}"
    let body ← match th with
      | .thmInfo t => pure t.value
      | .defnInfo d => pure d.value
      | _ => throwError "no body: {caller}"
    unless body.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
