/-
SPDX-License-Identifier: Apache-2.0
Proof audit: declarations, direct proof dependencies and transitive axioms.
-/
import Corollaries
import Lean

#check @DualClock.test_iff
#check @RankRead.Model.score_lower
#check @RankRead.Model.exact_score
#check @RankRead.Model.direct_identity
#check @RankRead.Model.seed_ledger
#check @RankRead.Model.finite_certificate
#check @DualClock.best_map
#check @DualClock.best_zero
#check @DualClock.Partition.test
#check @DualClock.Partition.winner_law
#check @RankRead.Model.swap_exact
#check @RankRead.Model.refine_certificate
#check @DualClock.exact_reciprocity
#check @RankRead.Model.clock_ledger
#check @DualClock.support_iff
#check @DualClock.reciprocal
#check @DualClock.fixed_frontier
#check @DualClock.exact_approximation
#check @DualClock.normalized_intercept
#check @DualClock.balanced_mean
#check @DualClock.Fp_reciprocal
#check @DualClock.Jp_continuous
#check @DualClock.Jp_strict
#check @DualClock.Jp_bijective
#check @DualClock.fixed_marginal_duality
#check @DualClock.finite_information_approximation
#check @DualClock.interior_unattained
#check @DualClock.endpoints
#check @DualClock.normalized_unique
#check @DualClock.Fp_derivative
#check @DualClock.parametric
#check @DualClock.Fp_uniform
#check @RankRead.Model.finite_alphabet_bounds
#check @DualClock.alphabet_duality
#check @DualClock.scaled_intercept
#check @DualClock.derivative_reciprocal
#check @DualClock.equation_seven
#check @DualClock.center_eq
#check @DualClock.mg_formula
#check @DualClock.Λ_integral
#check @DualClock.strict_Jensen
#check @DualClock.average_lower
#check @DualClock.Λ_limit
#check @DualClock.Λinf_strict
#check @DualClock.positive_slope
#check @DualClock.inverse_unique
#check @DualClock.slope_control
#check @DualClock.unlimited_approximation
#check @DualClock.unlimited_strict
#check @DualClock.unrestricted_duality
#check @DualClock.max_winner
#check @DualClock.every_positive_slope
#check @DualClock.unique_equation

#print axioms DualClock.test_iff
#print axioms RankRead.Model.score_lower
#print axioms RankRead.Model.exact_score
#print axioms RankRead.Model.direct_identity
#print axioms RankRead.Model.seed_ledger
#print axioms RankRead.Model.finite_certificate
#print axioms DualClock.best_map
#print axioms DualClock.best_zero
#print axioms DualClock.Partition.test
#print axioms DualClock.Partition.winner_law
#print axioms RankRead.Model.swap_exact
#print axioms RankRead.Model.refine_certificate
#print axioms DualClock.exact_reciprocity
#print axioms RankRead.Model.clock_ledger
#print axioms DualClock.support_iff
#print axioms DualClock.reciprocal
#print axioms DualClock.fixed_frontier
#print axioms DualClock.exact_approximation
#print axioms DualClock.normalized_intercept
#print axioms DualClock.balanced_mean
#print axioms DualClock.Fp_reciprocal
#print axioms DualClock.Jp_continuous
#print axioms DualClock.Jp_strict
#print axioms DualClock.Jp_bijective
#print axioms DualClock.fixed_marginal_duality
#print axioms DualClock.finite_information_approximation
#print axioms DualClock.interior_unattained
#print axioms DualClock.endpoints
#print axioms DualClock.normalized_unique
#print axioms DualClock.Fp_derivative
#print axioms DualClock.parametric
#print axioms DualClock.Fp_uniform
#print axioms RankRead.Model.finite_alphabet_bounds
#print axioms DualClock.alphabet_duality
#print axioms DualClock.scaled_intercept
#print axioms DualClock.derivative_reciprocal
#print axioms DualClock.equation_seven
#print axioms DualClock.center_eq
#print axioms DualClock.mg_formula
#print axioms DualClock.Λ_integral
#print axioms DualClock.strict_Jensen
#print axioms DualClock.average_lower
#print axioms DualClock.Λ_limit
#print axioms DualClock.Λinf_strict
#print axioms DualClock.positive_slope
#print axioms DualClock.inverse_unique
#print axioms DualClock.slope_control
#print axioms DualClock.unlimited_approximation
#print axioms DualClock.unlimited_strict
#print axioms DualClock.unrestricted_duality
#print axioms DualClock.max_winner
#print axioms DualClock.every_positive_slope
#print axioms DualClock.unique_equation

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PrefixLayers","FiniteLaw","RankReading","Priority","SortedLayer","Experiment","RankTheorem","SharpRank","Extrema","SeedCompression","Fractional","SoftChannel","PowerRows","ScoreTest","Separation","ExactScore","GibbsLedger","MaxStable","FiniteClock","Swap","ExactBudget","ClockLedger","Support","BoundaryRegion","ExactFrontier","ClockTangent","EdgeValues","Balanced","Legendre","StrictGap","TiltGeometry","ParametricDual","Uniform","FixedAlphabet","EverySlope","ClockMoment","SampleMean","StrictJensen","Truncation","ClockLimit","GammaEdge","GlobalInverse","SlopeControl","Unrestricted","Corollaries"]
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
      ("DualClock.test_iff","SoftPrice.cross_lower"),
      ("DualClock.test_iff","RankRead.push_active"),
      ("RankRead.Model.earned_le","RankRead.Model.Hstar_attained"),
      ("RankRead.Model.earned_le","RankRead.Model.shift_earned"),
      ("RankRead.Model.score_lower","RankRead.Model.earned_le"),
      ("RankRead.Model.score_lower","DualClock.test_iff"),
      ("RankRead.Model.hull_lower","RankRead.Model.Hstar_le_seed"),
      ("RankRead.Model.dual_approx","RankRead.Model.hull_lower"),
      ("RankRead.Model.dual_approx","RankRead.Model.optimum_mem"),
      ("RankRead.Model.dual_approx","geometric_hahn_banach_point_closed"),
      ("RankRead.Model.exact_score","DualClock.compact_box"),
      ("RankRead.Model.exact_score","RankRead.Model.earned_le"),
      ("RankRead.Model.exact_score","RankRead.Model.dual_approx"),
      ("RankRead.Model.exact_score","RankRead.Model.clip_valid"),
      ("DualClock.kl_zero","DualClock.kl_identity"),
      ("DualClock.kl_zero","SoftPrice.cross_equal"),
      ("DualClock.potential_identity","DualClock.gibbs"),
      ("RankRead.Model.seed_ledger","DualClock.potential_identity"),
      ("RankRead.Model.seed_ledger","RankRead.Model.shift_marginal"),
      ("RankRead.Model.direct_identity","DualClock.potential_identity"),
      ("RankRead.Model.finite_certificate","RankRead.Model.score_lower"),
      ("RankRead.Model.finite_certificate","RankRead.Model.direct_identity"),
      ("RankRead.Model.finite_certificate","RankRead.Model.seed_ledger"),
      ("DualClock.raw_tail","DualClock.raw_cdf"),
      ("DualClock.raw_integrable","DualClock.raw_tail"),
      ("DualClock.raw_integrable","MeasureTheory.lintegral_eq_lintegral_meas_lt"),
      ("DualClock.G_int","DualClock.raw_integrable"),
      ("DualClock.best_map","DualClock.raw_cdf"),
      ("DualClock.best_map","MeasureTheory.Measure.pi_pi"),
      ("DualClock.best_zero","DualClock.best_map"),
      ("DualClock.best_zero","DualClock.raw_integrable"),
      ("DualClock.best_zero","DualClock.centered_best"),
      ("DualClock.Partition.weighted_read","RankRead.integral_fibres"),
      ("DualClock.Partition.weighted_read","DualClock.Partition.score_integral"),
      ("DualClock.Partition.test","DualClock.best_zero"),
      ("DualClock.Partition.test","DualClock.Partition.weighted_read"),
      ("DualClock.Partition.winner_law","DualClock.Partition.test"),
      ("DualClock.Partition.winner_law","SoftPrice.cross_equal"),
      ("DualClock.Partition.winner_law","DualClock.best_zero"),
      ("DualClock.Partition.winner_law","DualClock.winner_exact"),
      ("RankRead.Model.canonical_saturated","DualClock.Partition.winner_law"),
      ("RankRead.Model.canonical_saturated","DualClock.Partition.test"),
      ("RankRead.Model.transpose_values","RankRead.Model.saturation_identity"),
      ("RankRead.Model.transpose_values","RankRead.Model.Hstar_le_seed"),
      ("RankRead.Model.transpose_values","RankRead.Model.score_lower"),
      ("RankRead.Model.swap_exact","RankRead.Model.transpose_values"),
      ("RankRead.Model.swap_exact","RankRead.Model.canonical_saturated"),
      ("RankRead.Model.refine_certificate","RankRead.Model.refine_keep"),
      ("RankRead.Model.refine_certificate","RankRead.Model.refine_marginal"),
      ("RankRead.Model.refine_certificate","RankRead.Model.refine_noise"),
      ("RankRead.Model.refine_certificate","RankRead.Model.positive_version"),
      ("DualClock.exchange","RankRead.Model.refine_certificate"),
      ("DualClock.exchange","RankRead.Model.transpose_values"),
      ("DualClock.exact_reciprocity","DualClock.exchange"),
      ("DualClock.Partition.ledger","DualClock.Partition.expected_reward"),
      ("DualClock.Partition.ledger","DualClock.reward_identity"),
      ("RankRead.Model.clock_ledger","DualClock.Partition.ledger"),
      ("RankRead.Model.clock_ledger","RankRead.Model.canonical_saturated"),
      ("RankRead.Model.clock_ledger","RankRead.Model.saturation_identity"),
      ("RankRead.Model.clock_upper","RankRead.Model.clock_ledger"),
      ("DualClock.chosen_limit","DualClock.reward_in_law"),
      ("DualClock.chosen_limit","DualClock.reward_sigma"),
      ("DualClock.integrated_limit","DualClock.chosen_limit"),
      ("DualClock.integrated_limit","MeasureTheory.tendsto_integral_of_dominated_convergence"),
      ("DualClock.all_scores","DualClock.integrated_limit"),
      ("DualClock.all_scores","DualClock.Partition.expected_reward"),
      ("DualClock.all_scores","DualClock.Partition.test"),
      ("DualClock.support_iff","RankRead.Model.clock_upper"),
      ("DualClock.support_iff","DualClock.all_scores"),
      ("DualClock.support_iff","RankRead.Model.swap_exact"),
      ("DualClock.support_swapped","DualClock.support_iff"),
      ("DualClock.reciprocal","DualClock.support_swapped"),
      ("DualClock.reciprocal","DualClock.support_iff"),
      ("DualClock.region_convex","DualClock.join_mean"),
      ("DualClock.region_realize","RankRead.Model.refine_certificate"),
      ("DualClock.top_boundary","DualClock.region_realize"),
      ("DualClock.support_coefficients","DualClock.top_boundary"),
      ("DualClock.support_coefficients","DualClock.region_convex"),
      ("DualClock.support_coefficients","DualClock.region_interior"),
      ("DualClock.support_coefficients","geometric_hahn_banach_of_nonempty_interior_point"),
      ("DualClock.supporting_value","DualClock.support_coefficients"),
      ("DualClock.supporting_value","RankRead.Model.exact_score"),
      ("DualClock.supporting_value","DualClock.support_iff"),
      ("DualClock.fixed_frontier","DualClock.supporting_value"),
      ("DualClock.fixed_frontier","DualClock.frontier_le"),
      ("DualClock.tangent","hasDerivAt_integral_of_dominated_loc_of_deriv_le"),
      ("DualClock.tangent","DualClock.path_derivative"),
      ("DualClock.stationary_origin","DualClock.tangent"),
      ("DualClock.stationary_origin","DualClock.G_zero"),
      ("DualClock.small_slope","DualClock.stationary_origin"),
      ("DualClock.dual_at_H","DualClock.small_slope"),
      ("DualClock.dual_at_H","DualClock.reciprocal"),
      ("DualClock.frontier_lt","DualClock.small_slope"),
      ("DualClock.frontier_involution","DualClock.reverse_upper"),
      ("DualClock.frontier_involution","DualClock.interior_contact"),
      ("DualClock.dual_all","DualClock.fixed_frontier"),
      ("DualClock.dual_all","DualClock.dual_at_H"),
      ("DualClock.intercept","DualClock.recenter"),
      ("DualClock.intercept","DualClock.ceiling_continuous"),
      ("DualClock.balanced_mean","DualClock.tangent"),
      ("DualClock.balanced_mean","DualClock.Fp_le"),
      ("DualClock.Fp_reciprocal","DualClock.intercept"),
      ("DualClock.Fp_reciprocal","DualClock.center_scale"),
      ("DualClock.saving_identity","DualClock.dual_all"),
      ("DualClock.saving_identity","DualClock.line_le"),
      ("DualClock.Jp_strict","DualClock.frontier_strict"),
      ("DualClock.inverse_spec","DualClock.saving_identity"),
      ("DualClock.inverse_spec","DualClock.frontier_involution"),
      ("DualClock.Jp_continuous","DualClock.Jp_bijective"),
      ("DualClock.fixed_marginal_duality","DualClock.saving_identity"),
      ("DualClock.fixed_marginal_duality","DualClock.inverse_spec"),
      ("DualClock.fixed_marginal_duality","DualClock.information_eq"),
      ("DualClock.finite_information_approximation","DualClock.exact_approximation"),
      ("DualClock.finite_information_approximation","DualClock.inverse_spec"),
      ("DualClock.excess_positive","DualClock.clock_spread"),
      ("DualClock.excess_positive","DualClock.kl_zero"),
      ("DualClock.strict_cost","DualClock.excess_positive"),
      ("DualClock.strict_cost","RankRead.Model.clock_ledger"),
      ("DualClock.interior_unattained","DualClock.strict_cost"),
      ("DualClock.integrated_remainder","DualClock.point_remainder"),
      ("DualClock.integrated_remainder","DualClock.balanced_mean"),
      ("DualClock.slope_bound","DualClock.integrated_remainder"),
      ("DualClock.strict_slope","DualClock.clock_spread"),
      ("DualClock.strict_slope","DualClock.zero_tilt_gap"),
      ("DualClock.normalized_unique","DualClock.intercept_shift"),
      ("DualClock.Fp_derivative","DualClock.slope_bound"),
      ("DualClock.Fp_derivative","DualClock.sandwich_derivative"),
      ("DualClock.parametric","DualClock.interior_contact"),
      ("DualClock.parametric","DualClock.inverse_contact"),
      ("DualClock.parametric","DualClock.derivative_strict"),
      ("DualClock.parametric","DualClock.contact"),
      ("DualClock.uniform_mean","DualClock.clock_permute"),
      ("DualClock.uniform_mean","MeasureTheory.measurePreserving_piCongrLeft"),
      ("DualClock.ceiling_spread","DualClock.mean_kernel"),
      ("DualClock.ceiling_spread","DualClock.exp_ratio"),
      ("DualClock.Fp_uniform","DualClock.ceiling_spread"),
      ("DualClock.Fp_le_uniform","DualClock.ceiling_spread"),
      ("RankRead.Model.level_upper","RankRead.Model.clock_upper"),
      ("RankRead.Model.level_upper","DualClock.Fp_le_uniform"),
      ("RankRead.Model.swapped_upper","RankRead.Model.level_upper"),
      ("RankRead.Model.swapped_upper","RankRead.Model.swap_exact"),
      ("RankRead.Model.finite_alphabet_bounds","RankRead.Model.level_upper"),
      ("RankRead.Model.finite_alphabet_bounds","RankRead.Model.swapped_upper"),
      ("RankRead.Model.finite_alphabet_bounds","DualClock.Fp_uniform"),
      ("DualClock.absolute_costs","DualClock.fixed_marginal_duality"),
      ("DualClock.absolute_costs","RankRead.Model.finite_alphabet_bounds"),
      ("DualClock.absolute_savings","DualClock.fixed_marginal_duality"),
      ("DualClock.absolute_savings","RankRead.Model.finite_alphabet_bounds"),
      ("DualClock.alphabet_duality","DualClock.absolute_costs"),
      ("DualClock.alphabet_duality","DualClock.absolute_savings"),
      ("DualClock.scaled_intercept","DualClock.center_scale"),
      ("DualClock.scaled_intercept","DualClock.Fp_reciprocal"),
      ("DualClock.scaled_intercept","DualClock.normalized_unique"),
      ("DualClock.Fp_origin","DualClock.stationary_origin"),
      ("DualClock.Fp_origin","DualClock.Fp_derivative"),
      ("DualClock.derivative_reciprocal","DualClock.Fp_smooth"),
      ("DualClock.derivative_reciprocal","DualClock.Fp_reciprocal"),
      ("DualClock.interior_derivative","DualClock.Fp_origin"),
      ("DualClock.interior_derivative","DualClock.derivative_strict"),
      ("DualClock.interior_derivative","DualClock.derivative_reciprocal"),
      ("DualClock.interior_derivative","DualClock.strict_slope"),
      ("DualClock.equation_seven","DualClock.parametric"),
      ("DualClock.equation_seven","DualClock.interior_derivative"),
      ("DualClock.exponential_map","integral_exp_neg_Ioi"),
      ("DualClock.exponential_map","DualClock.raw_cdf"),
      ("DualClock.raw_formula","DualClock.exponential_map"),
      ("DualClock.center_eq","DualClock.raw_formula"),
      ("DualClock.center_eq","Real.eulerMascheroniConstant_eq_neg_deriv"),
      ("DualClock.center_eq","Real.deriv_Gamma_one_eq_integral_log"),
      ("DualClock.log_mg","DualClock.center_eq"),
      ("DualClock.mg_formula","DualClock.raw_formula"),
      ("DualClock.mg_formula","Real.Gamma_eq_integral"),
      ("DualClock.cross_zero","ProbabilityTheory.iIndepFun_pi"),
      ("DualClock.cross_zero","ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral"),
      ("DualClock.second_moment","DualClock.cross_zero"),
      ("DualClock.avg_exp_mean","DualClock.mg_formula"),
      ("DualClock.Λ_integral","DualClock.avg_log"),
      ("DualClock.strict_Jensen","DualClock.Λ_integral"),
      ("DualClock.strict_Jensen","DualClock.avg_exp_mean"),
      ("DualClock.strict_Jensen","DualClock.upper_event"),
      ("DualClock.strict_Jensen","DualClock.log_mg"),
      ("DualClock.mu_limit","MeasureTheory.tendsto_integral_of_dominated_convergence"),
      ("DualClock.mu_limit","DualClock.mg_formula"),
      ("DualClock.point_lower","DualClock.inverse_average"),
      ("DualClock.average_lower","DualClock.point_lower"),
      ("DualClock.average_lower","DualClock.Λ_integral"),
      ("DualClock.average_lower","DualClock.avg_exp_mean"),
      ("DualClock.average_lower","DualClock.second_moment"),
      ("DualClock.eventually_large","DualClock.average_lower"),
      ("DualClock.eventually_large","DualClock.mu_limit"),
      ("DualClock.Λ_limit","DualClock.strict_Jensen"),
      ("DualClock.Λ_limit","DualClock.eventually_large"),
      ("DualClock.Λinf_strict","DualClock.recurrence"),
      ("DualClock.Λinf_strict","Real.convexOn_log_Gamma"),
      ("DualClock.Λinf_strict","strictConcaveOn_log_Ioi"),
      ("DualClock.Λinf_large","DualClock.recurrence"),
      ("DualClock.boundary_zero","DualClock.Λinf_stationary"),
      ("DualClock.boundary_attained","DualClock.Λinf_large"),
      ("DualClock.inverse_eq","DualClock.boundary_attained"),
      ("DualClock.slope_price_strict","DualClock.Λinf_strict"),
      ("DualClock.positive_slope","DualClock.boundary_attained"),
      ("DualClock.positive_slope","DualClock.slope_price_strict"),
      ("DualClock.Λ_scale","DualClock.support_iff"),
      ("DualClock.Λ_scale","RankRead.Model.level_upper"),
      ("DualClock.local_budget","DualClock.eventually_large"),
      ("DualClock.local_budget","DualClock.Λ_mono"),
      ("DualClock.slope_control","DualClock.local_budget"),
      ("DualClock.slope_control","DualClock.eventually_large"),
      ("DualClock.slope_control","DualClock.Λ_scale"),
      ("DualClock.eventual_inverse","DualClock.slope_control"),
      ("DualClock.eventual_inverse","DualClock.inverse_spec"),
      ("DualClock.unlimited_ratio","DualClock.strict_Jensen"),
      ("DualClock.unlimited_ratio","RankRead.Model.swapped_upper"),
      ("DualClock.unlimited_strict","DualClock.unlimited_ratio"),
      ("DualClock.unlimited_strict","DualClock.boundary_attained"),
      ("DualClock.unlimited_approximation","DualClock.eventual_inverse"),
      ("DualClock.unlimited_approximation","DualClock.finite_information_approximation"),
      ("DualClock.unlimited_approximation","DualClock.unlimited_strict"),
      ("DualClock.unlimited_approach","DualClock.unlimited_approximation"),
      ("DualClock.unrestricted_duality","DualClock.unlimited_approach"),
      ("DualClock.unrestricted_duality","DualClock.inverse_eq"),
      ("DualClock.unrestricted_duality","DualClock.inverse_unique"),
      ("DualClock.unrestricted_duality","DualClock.unlimited_upper"),
      ("DualClock.max_winner","DualClock.best_zero"),
      ("DualClock.max_winner","DualClock.Partition.winner_law"),
      ("DualClock.every_positive_slope","DualClock.positive_entropy"),
      ("DualClock.every_positive_slope","DualClock.equation_seven"),
      ("DualClock.every_positive_slope","DualClock.interior_derivative"),
      ("DualClock.unique_equation","DualClock.positive_slope"),
      ("DualClock.unique_equation","DualClock.slope_price_strict")] do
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
