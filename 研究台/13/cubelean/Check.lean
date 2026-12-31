/-
SPDX-License-Identifier: Apache-2.0
Proof audit: theorem signatures, direct dependencies and transitive axioms.
-/
import CubeOrder
import BiasLaw
import Lean

#check @CubeTest.pull_avg
#check @CubeTest.orthogonal
#check @CubeTest.corr_shift
#check @CubeTest.corr_contrast
#check @CubeTest.contrast_identity
#check @CubeTest.contrast_bound
#check @CubeTest.interval_duality
#check @CubeTest.integer_duality
#check @CubeTest.Replacement.transfer_gap
#check @CubeTest.Replacement.transfer
#check @CubeTest.Replacement.centered
#check @CubeTest.Replacement.order_bound
#check @CubeTest.Replacement.active_bound
#check @CubeTest.Replacement.saturation
#check @CubeTest.average_path
#check @CubeTest.Replacement.axis_fee
#check @CubeTest.Replacement.layer_bound
#check @CubeTest.Replacement.path_bound
#check @CubeTest.Replacement.noisy
#check @CubeTest.Replacement.Tight.flip
#check @CubeTest.Replacement.Tight.coding
#check @CubeTest.Replacement.Coding.group_size
#check @CubeTest.Replacement.Proper.once
#check @CubeTest.Replacement.Proper.twice
#check @CubeTest.Replacement.Coding.propagate
#check @CubeTest.Replacement.Coding.dichotomy
#check @CubeTest.Replacement.Coding.complementary
#check @CubeTest.Replacement.Coding.reading
#check @CubeTest.Replacement.Reading.factorization
#check @CubeTest.Replacement.binary_marginal
#check @CubeTest.Weights.trim_E
#check @CubeTest.mass_pos
#check @CubeTest.support_E
#check @CubeTest.event_pos
#check @CubeTest.Raw.trim_marginal
#check @CubeTest.Raw.trim_matched
#check @CubeTest.Raw.trim_proper
#check @CubeTest.Raw.trim_fails
#check @CubeTest.Raw.threshold
#check @CubeTest.Cyclic.propagate
#check @CubeTest.Cyclic.mixed_bijective
#check @CubeTest.Cyclic.no_singleton
#check @CubeTest.Cyclic.marginal
#check @CubeTest.Cyclic.matched
#check @CubeTest.Cyclic.proper
#check @CubeTest.Cyclic.failure_iff
#check @CubeTest.Cyclic.failure
#check @CubeTest.Cyclic.largest_failure
#check @CubeTest.threshold_iff
#check @CubeTest.Replacement.Tight.balance
#check @CubeTest.Replacement.Tight.incidence
#check @CubeTest.Replacement.Tight.conditional
#check @CubeTest.Replacement.Tight.cap
#check @CubeTest.Raw.failure_eq
#check @CubeTest.Raw.cap
#check @CubeTest.optimal_failure
#check @CubeTest.Replacement.Tight.same_or_opposite
#check @CubeTest.Replacement.Coding.new_selector
#check @CubeTest.Replacement.Coding.four_types
#check @CubeTest.Replacement.Coding.opposite_bits
#check @CubeTest.Replacement.Coding.mass_split
#check @CubeTest.Replacement.Coding.rates
#check @CubeTest.Replacement.Coding.gate
#check @CubeTest.Gate.failure_iff
#check @CubeTest.Gate.realized
#check @CubeTest.Replacement.Coding.all_special
#check @CubeTest.Replacement.Coding.exact_product
#check @CubeTest.Replacement.classification
#check @CubeTest.limits
#check @CubeTest.log_bound
#check @CubeTest.q_iff
#check @CubeTest.Bias.max_dominates
#check @CubeTest.Bias.recover
#check @CubeTest.Bias.moments
#check @CubeTest.Bias.unique

#print axioms CubeTest.pull_avg
#print axioms CubeTest.orthogonal
#print axioms CubeTest.corr_shift
#print axioms CubeTest.corr_contrast
#print axioms CubeTest.contrast_identity
#print axioms CubeTest.contrast_bound
#print axioms CubeTest.interval_duality
#print axioms CubeTest.integer_duality
#print axioms CubeTest.Replacement.transfer_gap
#print axioms CubeTest.Replacement.transfer
#print axioms CubeTest.Replacement.centered
#print axioms CubeTest.Replacement.order_bound
#print axioms CubeTest.Replacement.active_bound
#print axioms CubeTest.Replacement.saturation
#print axioms CubeTest.average_path
#print axioms CubeTest.Replacement.axis_fee
#print axioms CubeTest.Replacement.layer_bound
#print axioms CubeTest.Replacement.path_bound
#print axioms CubeTest.Replacement.noisy
#print axioms CubeTest.Replacement.Tight.flip
#print axioms CubeTest.Replacement.Tight.coding
#print axioms CubeTest.Replacement.Coding.group_size
#print axioms CubeTest.Replacement.Proper.once
#print axioms CubeTest.Replacement.Proper.twice
#print axioms CubeTest.Replacement.Coding.propagate
#print axioms CubeTest.Replacement.Coding.dichotomy
#print axioms CubeTest.Replacement.Coding.complementary
#print axioms CubeTest.Replacement.Coding.reading
#print axioms CubeTest.Replacement.Reading.factorization
#print axioms CubeTest.Replacement.binary_marginal
#print axioms CubeTest.Weights.trim_E
#print axioms CubeTest.mass_pos
#print axioms CubeTest.support_E
#print axioms CubeTest.event_pos
#print axioms CubeTest.Raw.trim_marginal
#print axioms CubeTest.Raw.trim_matched
#print axioms CubeTest.Raw.trim_proper
#print axioms CubeTest.Raw.trim_fails
#print axioms CubeTest.Raw.threshold
#print axioms CubeTest.Cyclic.propagate
#print axioms CubeTest.Cyclic.mixed_bijective
#print axioms CubeTest.Cyclic.no_singleton
#print axioms CubeTest.Cyclic.marginal
#print axioms CubeTest.Cyclic.matched
#print axioms CubeTest.Cyclic.proper
#print axioms CubeTest.Cyclic.failure_iff
#print axioms CubeTest.Cyclic.failure
#print axioms CubeTest.Cyclic.largest_failure
#print axioms CubeTest.threshold_iff
#print axioms CubeTest.Replacement.Tight.balance
#print axioms CubeTest.Replacement.Tight.incidence
#print axioms CubeTest.Replacement.Tight.conditional
#print axioms CubeTest.Replacement.Tight.cap
#print axioms CubeTest.Raw.failure_eq
#print axioms CubeTest.Raw.cap
#print axioms CubeTest.optimal_failure
#print axioms CubeTest.Replacement.Tight.same_or_opposite
#print axioms CubeTest.Replacement.Coding.new_selector
#print axioms CubeTest.Replacement.Coding.four_types
#print axioms CubeTest.Replacement.Coding.opposite_bits
#print axioms CubeTest.Replacement.Coding.mass_split
#print axioms CubeTest.Replacement.Coding.rates
#print axioms CubeTest.Replacement.Coding.gate
#print axioms CubeTest.Gate.failure_iff
#print axioms CubeTest.Gate.realized
#print axioms CubeTest.Replacement.Coding.all_special
#print axioms CubeTest.Replacement.Coding.exact_product
#print axioms CubeTest.Replacement.classification
#print axioms CubeTest.limits
#print axioms CubeTest.log_bound
#print axioms CubeTest.q_iff
#print axioms CubeTest.Bias.max_dominates
#print axioms CubeTest.Bias.recover
#print axioms CubeTest.Bias.moments
#print axioms CubeTest.Bias.unique

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["AxisLaw","Midpoint","IntegerDual","Replacement","Equality","AveragePath","NoisyTransfer","NoisyPath","NoisyBound","Flip","Words","Selectors","Rigidity","BinaryMarginal","SupportAtoms","RawObstruction","Cyclic","Construction","Attainment","Incidence","OptimalFailure","FourTypes","Biases","Switch","AnyGate","Classification","CubeOrder","Odds","BiasLaw"]
  let refs := ["Fintype.prod_sum","Finset.mul_prod_erase","Finset.prod_boole","Finset.prod_le_prod₀","Finset.card_eq_two","Finset.sum_bij","Finset.sum_subtype","finCycle_eq_finRotate_iterate","Nat.le_log_of_pow_le","Nat.log_pow","Nat.sSup_mem","pow_unbounded_of_one_lt"]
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
      unless refs.contains c.toString || c.toString.startsWith "CubeTest." do continue
      let some callee := env.find? c | throwError "missing dependency: {c}"
      if callee.isTheorem then
        IO.println s!"USED\t{n}\t{c}"
  IO.println s!"TOTAL\t{items.size}"
