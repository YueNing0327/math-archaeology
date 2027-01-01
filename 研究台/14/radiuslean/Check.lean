/-
SPDX-License-Identifier: Apache-2.0
Public theorem types and axioms; full declaration inventory; direct uses
of local theorems and the listed Mathlib lemmas in elaborated terms.
-/
import RadiusSharp
import IntegerRadii
import Lean

#check @RadiusPhase.height_pos
#check @RadiusPhase.index_pos
#check @RadiusPhase.floor_idempotent
#check @RadiusPhase.polynomial_estimate
#check @RadiusPhase.phase_bounds
#check @RadiusPhase.below_original
#check @RadiusPhase.seed_window
#check @RadiusPhase.explicit_witness
#check @RadiusPhase.square_obstruction
#check @RadiusPhase.minimum_ninth
#check @RadiusPhase.sharp_ninth
#check @RadiusPhase.best_intercept
#check @RadiusPhase.best_constant
#check @RadiusPhase.repeat_gap
#check @RadiusPhase.phase_repeats
#check @RadiusPhase.radius_eq
#check @RadiusPhase.index_positive
#check @RadiusPhase.radius_positive
#check @RadiusPhase.index_grows
#check @RadiusPhase.radius_grows
#check @RadiusPhase.in_original_strip
#check @RadiusPhase.radius_floor
#check @RadiusPhase.ratio_data
#check @RadiusPhase.index_tendsto
#check @RadiusPhase.margin_pos
#check @RadiusPhase.eventual_margin
#check @RadiusPhase.eventual_hit
#check @RadiusPhase.infinitely_many
#check @RadiusPhase.rational_hits
#check @RadiusPhase.window_mem
#check @RadiusPhase.window_scaled
#check @RadiusPhase.amount_mono
#check @RadiusPhase.count_lower
#check @RadiusPhase.count_upper
#check @RadiusPhase.count_approx
#check @RadiusPhase.quadratic_spacing
#check @RadiusPhase.seed_spacing
#check @RadiusPhase.progression_count
#check @RadiusPhase.window_lower
#check @RadiusPhase.enough
#check @RadiusPhase.Accept.le
#check @RadiusPhase.candidate_mem
#check @RadiusPhase.class_iff
#check @RadiusPhase.seed_lt_period
#check @RadiusPhase.classes_positive
#check @RadiusPhase.decision
#check @RadiusPhase.simultaneous
#check @RadiusPhase.formula
#check @RadiusPhase.strict_valAt
#check @RadiusPhase.lift_integer
#check @RadiusPhase.tail_classes
#check @RadiusPhase.bounded_prefix
#check @RadiusPhase.tail_equiv
#check @RadiusPhase.no_overlap
#check @RadiusPhase.decode_class
#check @RadiusPhase.class_unique
#check @RadiusPhase.sum_classes
#check @RadiusPhase.slack_spec
#check @RadiusPhase.per_class
#check @RadiusPhase.exact_count
#check @RadiusPhase.rate
#check @RadiusPhase.kappa_count
#check @RadiusPhase.twice_seed_lt
#check @RadiusPhase.reflected_gap
#check @RadiusPhase.two_classes
#check @RadiusPhase.two_rate
#check @RadiusPhase.le_rounded
#check @RadiusPhase.tie_rule
#check @RadiusPhase.subtract_base
#check @RadiusPhase.height_interval
#check @RadiusPhase.phase_count
#check @RadiusPhase.predicted_le
#check @RadiusPhase.threshold_escapes
#check @RadiusPhase.drop_iff
#check @RadiusPhase.actual_drop_infinite
#check @RadiusPhase.single_step
#check @RadiusPhase.phase_average
#check @RadiusPhase.positive_weight
#check @RadiusPhase.coefficient_eq
#check @RadiusPhase.match_window
#check @RadiusPhase.integer_radii
#check @RadiusPhase.remainder_adapter

#print axioms RadiusPhase.height_pos
#print axioms RadiusPhase.index_pos
#print axioms RadiusPhase.floor_idempotent
#print axioms RadiusPhase.polynomial_estimate
#print axioms RadiusPhase.phase_bounds
#print axioms RadiusPhase.below_original
#print axioms RadiusPhase.seed_window
#print axioms RadiusPhase.explicit_witness
#print axioms RadiusPhase.square_obstruction
#print axioms RadiusPhase.minimum_ninth
#print axioms RadiusPhase.sharp_ninth
#print axioms RadiusPhase.best_intercept
#print axioms RadiusPhase.best_constant
#print axioms RadiusPhase.repeat_gap
#print axioms RadiusPhase.phase_repeats
#print axioms RadiusPhase.radius_eq
#print axioms RadiusPhase.index_positive
#print axioms RadiusPhase.radius_positive
#print axioms RadiusPhase.index_grows
#print axioms RadiusPhase.radius_grows
#print axioms RadiusPhase.in_original_strip
#print axioms RadiusPhase.radius_floor
#print axioms RadiusPhase.ratio_data
#print axioms RadiusPhase.index_tendsto
#print axioms RadiusPhase.margin_pos
#print axioms RadiusPhase.eventual_margin
#print axioms RadiusPhase.eventual_hit
#print axioms RadiusPhase.infinitely_many
#print axioms RadiusPhase.rational_hits
#print axioms RadiusPhase.window_mem
#print axioms RadiusPhase.window_scaled
#print axioms RadiusPhase.amount_mono
#print axioms RadiusPhase.count_lower
#print axioms RadiusPhase.count_upper
#print axioms RadiusPhase.count_approx
#print axioms RadiusPhase.quadratic_spacing
#print axioms RadiusPhase.seed_spacing
#print axioms RadiusPhase.progression_count
#print axioms RadiusPhase.window_lower
#print axioms RadiusPhase.enough
#print axioms RadiusPhase.Accept.le
#print axioms RadiusPhase.candidate_mem
#print axioms RadiusPhase.class_iff
#print axioms RadiusPhase.seed_lt_period
#print axioms RadiusPhase.classes_positive
#print axioms RadiusPhase.decision
#print axioms RadiusPhase.simultaneous
#print axioms RadiusPhase.formula
#print axioms RadiusPhase.strict_valAt
#print axioms RadiusPhase.lift_integer
#print axioms RadiusPhase.tail_classes
#print axioms RadiusPhase.bounded_prefix
#print axioms RadiusPhase.tail_equiv
#print axioms RadiusPhase.no_overlap
#print axioms RadiusPhase.decode_class
#print axioms RadiusPhase.class_unique
#print axioms RadiusPhase.sum_classes
#print axioms RadiusPhase.slack_spec
#print axioms RadiusPhase.per_class
#print axioms RadiusPhase.exact_count
#print axioms RadiusPhase.rate
#print axioms RadiusPhase.kappa_count
#print axioms RadiusPhase.twice_seed_lt
#print axioms RadiusPhase.reflected_gap
#print axioms RadiusPhase.two_classes
#print axioms RadiusPhase.two_rate
#print axioms RadiusPhase.le_rounded
#print axioms RadiusPhase.tie_rule
#print axioms RadiusPhase.subtract_base
#print axioms RadiusPhase.height_interval
#print axioms RadiusPhase.phase_count
#print axioms RadiusPhase.predicted_le
#print axioms RadiusPhase.threshold_escapes
#print axioms RadiusPhase.drop_iff
#print axioms RadiusPhase.actual_drop_infinite
#print axioms RadiusPhase.single_step
#print axioms RadiusPhase.phase_average
#print axioms RadiusPhase.positive_weight
#print axioms RadiusPhase.coefficient_eq
#print axioms RadiusPhase.match_window
#print axioms RadiusPhase.integer_radii
#print axioms RadiusPhase.remainder_adapter

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := ["RadiusPhase",
    "RadiusSharp",
    "RadiusProgression",
    "RadiusTail",
    "RadiusCounting",
    "RadiusFamily",
    "RadiusClasses",
    "RadiusLift",
    "RadiusDisjoint",
    "RadiusAsymptotic",
    "RadiusReflection",
    "RadiusRounding",
    "RadiusStairs",
    "IntegerRadii"]
  let refs := ["Nat.floor_lt",
    "Nat.floor_le",
    "Nat.lt_floor_add_one",
    "Nat.card_Ico",
    "Nat.card_Ioc",
    "Set.infinite_range_of_injective",
    "Filter.eventually_all_finite",
    "Real.sqrt_lt_sqrt_iff",
    "Real.sqrt_le_sqrt_iff",
    "Finset.card_biUnion",
    "Finset.abs_sum_le_sum_abs",
    "Int.fract_add_floor",
    "Nat.ceil_add_natCast",
    "Nat.le_floor_iff",
    "Nat.lt_ceil",
    "Filter.tendsto_atTop_mono"]
  let mut items := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if modules.contains mod then items := items.push (n, mod)
  for (n, mod) in items.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for x in axs do
      unless ["Classical.choice","propext","Quot.sound"].contains x.toString do
        throwError "nonstandard dependency of {n}: {x}"
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
    let some info := env.find? n | throwError "missing declaration: {n}"
    let body ← match info with
      | .thmInfo t => pure t.value
      | .defnInfo d => pure d.value
      | _ => continue
    for c in body.getUsedConstantsAsSet.toList.mergeSort (fun a b => a.toString < b.toString) do
      unless refs.contains c.toString || c.toString.startsWith "RadiusPhase." do continue
      let some callee := env.find? c | throwError "missing dependency: {c}"
      if callee.isTheorem then
        IO.println s!"USED\t{n}\t{c}"
  IO.println s!"TOTAL\t{items.size}"
