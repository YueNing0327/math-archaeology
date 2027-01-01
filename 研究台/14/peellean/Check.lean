/-
SPDX-License-Identifier: Apache-2.0
Proof audit: theorem signatures, direct dependencies and transitive axioms.
-/
import Diagnostic
import Lean

#check @Peel.gap
#check @Peel.gap_strict
#check @Peel.common_logsum
#check @Peel.common_strict
#check @Peel.product_test
#check @Peel.ent_derivative
#check @Peel.chi_upper
#check @Peel.cell_gain
#check @Peel.finite_gain
#check @Peel.safe
#check @Peel.step_bound
#check @Peel.Model.feasible
#check @Peel.Model.fits_iff_cells
#check @Peel.Model.Fits.support
#check @Peel.Model.Fits.ac
#check @Peel.Model.Fits.fixed_score
#check @Peel.Model.ledger
#check @Peel.Model.Fits.score_bound
#check @Peel.Model.reference
#check @Peel.Model.greatest_peel
#check @Peel.Model.factor_min
#check @Peel.Model.eps_range
#check @Peel.Model.full_product
#check @Peel.Model.mix
#check @Peel.Model.rho_nonneg
#check @Peel.Model.rho_total
#check @Peel.Model.rho_axes
#check @Peel.Model.star_fits
#check @Peel.Model.star_column
#check @Peel.Model.row_kl
#check @Peel.Model.total_kl
#check @Peel.Model.flat_iff_kl
#check @Peel.Model.lower_at_star
#check @Peel.Model.star_exact
#check @Peel.Model.original_lower
#check @Peel.Model.original_strict
#check @Peel.Model.compact
#check @Peel.Model.continuous_conditional
#check @Peel.Model.maximum
#check @Peel.Model.peeling
#check @Peel.Model.full
#check @Peel.Model.equality_forces
#check @Peel.Model.cert_identity
#check @Peel.Model.cert_sub
#check @Peel.Model.cert_local
#check @Peel.Model.equality_of_tests
#check @Peel.Model.sharp
#check @Peel.Model.Fits.eventually_move
#check @Peel.Model.Fits.stationary
#check @Peel.Model.probe_sum
#check @Peel.Model.probe_total
#check @Peel.Model.probe_fixed
#check @Peel.Model.probe_supported
#check @Peel.Model.Fits.local_posterior
#check @Peel.Model.additivity_forced
#check @Peel.Model.criterion
#check @Peel.Model.direct_if_equal
#check @Peel.Model.direct_pos
#check @Peel.Model.direct_zero
#check @Peel.Model.equality_rectangle
#check @Peel.Model.blank_binary
#check @Peel.Model.blank_eta
#check @Peel.Model.trim_M
#check @Peel.Model.trim_eta
#check @Peel.Model.trim_eps
#check @Peel.Model.sharp_positive
#check @Peel.Model.same_nu
#check @Peel.Model.same_residual
#check @Peel.Model.minimax
#check @Peel.Model.sandwich
#check @Peel.Model.Fits.gain
#check @Peel.Model.Fits.award_bound
#check @Peel.Model.slack_nonneg
#check @Peel.Model.slack_identity
#check @Peel.Model.slack_zero
#check @Peel.Model.improvement
#check @Peel.Model.probe_gain
#check @Peel.Model.detect
#check @Peel.Model.witness

#print axioms Peel.gap
#print axioms Peel.gap_strict
#print axioms Peel.common_logsum
#print axioms Peel.common_strict
#print axioms Peel.product_test
#print axioms Peel.ent_derivative
#print axioms Peel.chi_upper
#print axioms Peel.cell_gain
#print axioms Peel.finite_gain
#print axioms Peel.safe
#print axioms Peel.step_bound
#print axioms Peel.Model.feasible
#print axioms Peel.Model.fits_iff_cells
#print axioms Peel.Model.Fits.support
#print axioms Peel.Model.Fits.ac
#print axioms Peel.Model.Fits.fixed_score
#print axioms Peel.Model.ledger
#print axioms Peel.Model.Fits.score_bound
#print axioms Peel.Model.reference
#print axioms Peel.Model.greatest_peel
#print axioms Peel.Model.factor_min
#print axioms Peel.Model.eps_range
#print axioms Peel.Model.full_product
#print axioms Peel.Model.mix
#print axioms Peel.Model.rho_nonneg
#print axioms Peel.Model.rho_total
#print axioms Peel.Model.rho_axes
#print axioms Peel.Model.star_fits
#print axioms Peel.Model.star_column
#print axioms Peel.Model.row_kl
#print axioms Peel.Model.total_kl
#print axioms Peel.Model.flat_iff_kl
#print axioms Peel.Model.lower_at_star
#print axioms Peel.Model.star_exact
#print axioms Peel.Model.original_lower
#print axioms Peel.Model.original_strict
#print axioms Peel.Model.compact
#print axioms Peel.Model.continuous_conditional
#print axioms Peel.Model.maximum
#print axioms Peel.Model.peeling
#print axioms Peel.Model.full
#print axioms Peel.Model.equality_forces
#print axioms Peel.Model.cert_identity
#print axioms Peel.Model.cert_sub
#print axioms Peel.Model.cert_local
#print axioms Peel.Model.equality_of_tests
#print axioms Peel.Model.sharp
#print axioms Peel.Model.Fits.eventually_move
#print axioms Peel.Model.Fits.stationary
#print axioms Peel.Model.probe_sum
#print axioms Peel.Model.probe_total
#print axioms Peel.Model.probe_fixed
#print axioms Peel.Model.probe_supported
#print axioms Peel.Model.Fits.local_posterior
#print axioms Peel.Model.additivity_forced
#print axioms Peel.Model.criterion
#print axioms Peel.Model.direct_if_equal
#print axioms Peel.Model.direct_pos
#print axioms Peel.Model.direct_zero
#print axioms Peel.Model.equality_rectangle
#print axioms Peel.Model.blank_binary
#print axioms Peel.Model.blank_eta
#print axioms Peel.Model.trim_M
#print axioms Peel.Model.trim_eta
#print axioms Peel.Model.trim_eps
#print axioms Peel.Model.sharp_positive
#print axioms Peel.Model.same_nu
#print axioms Peel.Model.same_residual
#print axioms Peel.Model.minimax
#print axioms Peel.Model.sandwich
#print axioms Peel.Model.Fits.gain
#print axioms Peel.Model.Fits.award_bound
#print axioms Peel.Model.slack_nonneg
#print axioms Peel.Model.slack_identity
#print axioms Peel.Model.slack_zero
#print axioms Peel.Model.improvement
#print axioms Peel.Model.probe_gain
#print axioms Peel.Model.detect
#print axioms Peel.Model.witness

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["LogSum","Marginals","Ledger","Extraction","Reinsert","Maximum","Certificate","Blank","Variations","Criterion","Direct","SharpEntropy","LiveLabels","PeelTheorem","Gain","SafeStep","Diagnostic"]
  let refs := ["Fintype.prod_sum","Finset.prod_le_prod₀","Finset.prod_boole","Finset.sum_subtype","Real.log_le_sub_one_of_pos","Real.log_lt_sub_one_of_pos","Real.log_prod","Real.continuous_mul_log","Real.hasDerivAt_mul_log","IsLocalMax.hasDerivAt_eq_zero","IsCompact.exists_isMaxOn"]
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
    let some info := env.find? n | throwError "missing declaration: {n}"
    let body ← match info with
      | .thmInfo t => pure t.value
      | .defnInfo d => pure d.value
      | _ => continue
    for c in body.getUsedConstantsAsSet.toList.mergeSort (fun a b => a.toString < b.toString) do
      unless refs.contains c.toString || c.toString.startsWith "Peel." do continue
      let some callee := env.find? c | throwError "missing dependency: {c}"
      if callee.isTheorem then
        IO.println s!"USED\t{n}\t{c}"
  IO.println s!"TOTAL\t{items.size}"
