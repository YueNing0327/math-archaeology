/-
SPDX-License-Identifier: Apache-2.0
Proof audit: declarations, direct proof dependencies and transitive axioms.
-/
import Endpoints
import Lean

#check @SoftPrice.System.attained
#check @SoftPrice.System.objective
#check @SoftPrice.System.monotone
#check @SoftPrice.System.concave
#check @SoftPrice.System.noise_derivative
#check @SoftPrice.row_optimum
#check @SoftPrice.System.variational
#check @SoftPrice.System.fixed_point
#check @SoftPrice.System.power_fixed_point
#check @SoftPrice.System.every_power
#check @SoftPrice.System.optimal_marginal
#check @SoftPrice.System.fixed_endpoint
#check @RankRead.Model.endpoint_zero
#check @RankRead.Model.endpoint_one
#check @SoftPrice.System.log_mgf_test
#check @SoftPrice.System.spectral
#check @SoftPrice.System.active_columns
#check @SoftPrice.System.support_bound
#check @SoftPrice.entropy_split
#check @SoftPrice.System.noise_floor
#check @SoftPrice.System.optimal_signal
#check @SoftPrice.System.independent_cost
#check @SoftPrice.System.witness_product
#check @SoftPrice.System.product_failure
#check @SoftPrice.System.single_failure
#check @SoftPrice.System.uniform_failure
#check @SoftPrice.System.eventually_failure
#check @SoftPrice.System.strict_block_price

#print axioms SoftPrice.System.attained
#print axioms SoftPrice.System.objective
#print axioms SoftPrice.System.monotone
#print axioms SoftPrice.System.concave
#print axioms SoftPrice.System.noise_derivative
#print axioms SoftPrice.row_optimum
#print axioms SoftPrice.System.variational
#print axioms SoftPrice.System.fixed_point
#print axioms SoftPrice.System.power_fixed_point
#print axioms SoftPrice.System.every_power
#print axioms SoftPrice.System.optimal_marginal
#print axioms SoftPrice.System.fixed_endpoint
#print axioms RankRead.Model.endpoint_zero
#print axioms RankRead.Model.endpoint_one
#print axioms SoftPrice.System.log_mgf_test
#print axioms SoftPrice.System.spectral
#print axioms SoftPrice.System.active_columns
#print axioms SoftPrice.System.support_bound
#print axioms SoftPrice.entropy_split
#print axioms SoftPrice.System.noise_floor
#print axioms SoftPrice.System.optimal_signal
#print axioms SoftPrice.System.independent_cost
#print axioms SoftPrice.System.witness_product
#print axioms SoftPrice.System.product_failure
#print axioms SoftPrice.System.single_failure
#print axioms SoftPrice.System.uniform_failure
#print axioms SoftPrice.System.eventually_failure
#print axioms SoftPrice.System.strict_block_price

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["PrefixLayers","FiniteLaw","RankReading","Priority","SortedLayer","Experiment","RankTheorem","SharpRank","Extrema","Fractional","SoftChannel","PowerRows","Variational","ExponentialTilt","Spectral","ActiveColumns","Signal","IndependentBlocks","Failure","Endpoints"]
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
      ("SoftPrice.System.minimum","SoftPrice.System.compact_poly"),
      ("SoftPrice.System.minimum","SoftPrice.System.continuous_potential"),
      ("SoftPrice.System.minimum","IsCompact.exists_isMinOn"),
      ("SoftPrice.System.continuous_potential","Real.continuous_mul_log"),
      ("SoftPrice.System.attained","SoftPrice.System.minimum"),
      ("SoftPrice.System.price_le","SoftPrice.System.minimum"),
      ("SoftPrice.System.monotone","SoftPrice.System.price_le"),
      ("SoftPrice.System.monotone","SoftPrice.System.attained"),
      ("SoftPrice.System.concave","SoftPrice.System.price_le"),
      ("SoftPrice.System.concave","SoftPrice.System.attained"),
      ("SoftPrice.System.noise_derivative","SoftPrice.System.price_le"),
      ("SoftPrice.cross_lower","RankRead.Law.log_score"),
      ("SoftPrice.cross_equal","Real.log_lt_sub_one_of_pos"),
      ("SoftPrice.row_optimum","SoftPrice.cross_lower"),
      ("SoftPrice.row_optimum","SoftPrice.cross_equal"),
      ("SoftPrice.row_optimum","RankRead.Law.E_support"),
      ("SoftPrice.System.power_compare","SoftPrice.row_optimum"),
      ("SoftPrice.System.power_compare","SoftPrice.System.log_norm"),
      ("SoftPrice.System.score_le_cost","SoftPrice.System.power_compare"),
      ("SoftPrice.System.score_le_cost","SoftPrice.System.hard_row"),
      ("SoftPrice.System.response_identity","SoftPrice.System.power_compare"),
      ("SoftPrice.System.response_cost_le","SoftPrice.System.response_identity"),
      ("SoftPrice.System.response_cost_le","SoftPrice.cross_lower"),
      ("SoftPrice.System.price_le_score","SoftPrice.System.response_cost_le"),
      ("SoftPrice.System.optimal_marginal","SoftPrice.System.score_le_cost"),
      ("SoftPrice.System.optimal_marginal","SoftPrice.System.price_le_score"),
      ("SoftPrice.System.variational","SoftPrice.System.optimal_marginal"),
      ("SoftPrice.System.variational","SoftPrice.System.attained"),
      ("SoftPrice.System.variational","SoftPrice.System.price_le_score"),
      ("SoftPrice.System.fixed_point","SoftPrice.System.response_identity"),
      ("SoftPrice.System.fixed_point","SoftPrice.cross_equal"),
      ("SoftPrice.System.every_power","SoftPrice.System.optimal_marginal"),
      ("SoftPrice.System.every_power","SoftPrice.System.power_compare"),
      ("SoftPrice.System.fixed_endpoint","SoftPrice.System.fixed_point"),
      ("SoftPrice.System.fixed_endpoint","SoftPrice.System.fixed_cost"),
      ("SoftPrice.System.power_fixed_point","SoftPrice.System.fixed_point"),
      ("RankRead.Model.endpoint_one","SoftPrice.System.fixed_endpoint"),
      ("SoftPrice.System.tilted_score","SoftPrice.power_tilt"),
      ("SoftPrice.System.tilted_score","SoftPrice.System.log_norm"),
      ("SoftPrice.System.log_mgf_test","SoftPrice.System.tilted_score"),
      ("SoftPrice.System.log_mgf_test","SoftPrice.System.every_power"),
      ("SoftPrice.System.log_mgf_test","SoftPrice.System.optimal_marginal"),
      ("SoftPrice.System.log_mgf_test","SoftPrice.System.price_le_score"),
      ("SoftPrice.second_nonneg","isLocalMax_of_deriv_deriv_neg"),
      ("SoftPrice.log_deriv","SoftPrice.mgf_deriv"),
      ("SoftPrice.log_second","SoftPrice.mgf_deriv"),
      ("SoftPrice.log_second","SoftPrice.E_deriv"),
      ("SoftPrice.System.within_bound","SoftPrice.System.log_mgf_test"),
      ("SoftPrice.System.within_bound","SoftPrice.log_second"),
      ("SoftPrice.System.within_bound","SoftPrice.log_deriv"),
      ("SoftPrice.System.within_bound","SoftPrice.second_nonneg"),
      ("SoftPrice.System.spectral","SoftPrice.System.decompose"),
      ("SoftPrice.System.spectral","SoftPrice.System.within_bound"),
      ("SoftPrice.System.kernel_zero","SoftPrice.System.spectral"),
      ("SoftPrice.System.kernel_zero","SoftPrice.zero_variance"),
      ("SoftPrice.System.active_columns","SoftPrice.System.kernel_zero"),
      ("SoftPrice.System.active_columns","SoftPrice.System.every_power"),
      ("SoftPrice.System.support_bound","SoftPrice.System.active_columns"),
      ("SoftPrice.System.support_bound","LinearIndependent.fintype_card_le_finrank"),
      ("SoftPrice.System.entropy_by_split","SoftPrice.entropy_split"),
      ("SoftPrice.System.relative_split","SoftPrice.System.entropy_by_split"),
      ("SoftPrice.System.relative_split","SoftPrice.System.card_limit"),
      ("SoftPrice.System.signal","SoftPrice.System.relative_split"),
      ("SoftPrice.System.signal","SoftPrice.System.decompose"),
      ("SoftPrice.System.signal","SoftPrice.bit_variance"),
      ("SoftPrice.System.optimal_signal","SoftPrice.System.signal"),
      ("SoftPrice.System.optimal_signal","SoftPrice.System.support_bound"),
      ("SoftPrice.System.optimal_signal","SoftPrice.System.noise_floor"),
      ("SoftPrice.E_product","Fintype.prod_sum"),
      ("SoftPrice.H_product","RankRead.Law.E_table"),
      ("SoftPrice.H_product","SoftPrice.atom_product"),
      ("SoftPrice.variance_product","SoftPrice.E_product"),
      ("SoftPrice.variance_product","SoftPrice.centered_product"),
      ("SoftPrice.System.independent_marginal","SoftPrice.E_product"),
      ("SoftPrice.System.independent_cost","SoftPrice.H_product"),
      ("SoftPrice.System.independent_cost","SoftPrice.System.independent_marginal"),
      ("SoftPrice.System.witness_product","SoftPrice.variance_product"),
      ("SoftPrice.System.witness_product","SoftPrice.E_product"),
      ("SoftPrice.System.product_failure","SoftPrice.System.witness_product"),
      ("SoftPrice.System.product_failure","SoftPrice.System.spectral"),
      ("SoftPrice.System.single_failure","SoftPrice.System.random_signal"),
      ("SoftPrice.System.single_failure","SoftPrice.System.normalize"),
      ("SoftPrice.System.single_failure","SoftPrice.System.product_failure"),
      ("SoftPrice.System.uniform_failure","SoftPrice.System.product_failure"),
      ("SoftPrice.System.uniform_failure","SoftPrice.System.independent_cost"),
      ("SoftPrice.System.uniform_failure","SoftPrice.System.optimal_signal"),
      ("SoftPrice.System.eventually_failure","SoftPrice.System.uniform_failure"),
      ("SoftPrice.System.eventually_failure","tendsto_pow_atTop_nhds_zero_of_lt_one"),
      ("SoftPrice.System.strict_block_price","SoftPrice.System.uniform_failure")] do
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
