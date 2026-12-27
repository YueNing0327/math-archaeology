import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
The two measures in this file are the positive and negative parts of the
difference between the law of a selected row and the original row law.
They have not yet been multiplied by the kernel factor (n-1)/n.
-/

open MeasureTheory
open scoped ENNReal

namespace JointEntropy

/-- On the positive side of the Hahn decomposition the density is at most K.
On the negative side the magnitude is at most 1. The *joint* measure
bound retains the disjointness of these two sides. -/
private theorem split_of_domination (K : ℝ≥0∞) {Y : Type*} [MeasurableSpace Y] {ν ξ : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (hle : ξ ≤ (K + 1) • ν) :
    ∃ (α β : Measure Y) (D : Set Y),
      MeasurableSet D ∧ IsFiniteMeasure α ∧ IsFiniteMeasure β ∧
      α + ν = β + ξ ∧ α + K • β ≤ K • ν ∧ β ≤ ν ∧
      (∀ S : Set Y, MeasurableSet S →
        α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D)) ∧
      (∀ S : Set Y, MeasurableSet S →
        β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ)) := by
  obtain ⟨D, hD⟩ := exists_isHahnDecomposition ν ξ
  let α := ξ.restrict D - ν.restrict D
  let β := ν.restrict Dᶜ - ξ.restrict Dᶜ
  have hα : α ≤ K • ν.restrict D := by
    refine Measure.sub_le_of_le_add ?_
    calc
      ξ.restrict D ≤ ((K + 1) • ν).restrict D :=
        Measure.restrict_mono Set.Subset.rfl hle
      _ = K • ν.restrict D + ν.restrict D := by
        rw [Measure.restrict_smul, add_smul, one_smul]
  have hβ : β ≤ ν.restrict Dᶜ := Measure.sub_le
  refine ⟨α, β, D, hD.measurableSet, by unfold α; infer_instance, by unfold β; infer_instance,
    ?_, ?_, hβ.trans Measure.restrict_le_self, ?_, ?_⟩
  · calc
      α + ν = α + (ν.restrict D + ν.restrict Dᶜ) := by
        rw [Measure.restrict_add_restrict_compl hD.measurableSet]
      _ = ξ.restrict D + ν.restrict Dᶜ := by
        rw [← add_assoc, show α + ν.restrict D = ξ.restrict D from
          Measure.sub_add_cancel_of_le hD.le_on]
      _ = β + (ξ.restrict Dᶜ + ξ.restrict D) := by
        rw [← add_assoc, show β + ξ.restrict Dᶜ = ν.restrict Dᶜ from
          Measure.sub_add_cancel_of_le hD.ge_on_compl, add_comm]
      _ = β + ξ := by rw [Measure.restrict_compl_add_restrict hD.measurableSet]
  · calc
      _ ≤ K • ν.restrict D + K • ν.restrict Dᶜ := by
        refine add_le_add hα ?_
        intro S
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (hβ S) _
      _ = K • ν := by
        rw [← smul_add, Measure.restrict_add_restrict_compl hD.measurableSet]
  · intro S hS
    unfold α
    rw [measureReal_def, Measure.sub_apply hS hD.le_on,
      ENNReal.toReal_sub_of_le (hD.le_on S) (measure_ne_top _ _),
      Measure.restrict_apply hS, Measure.restrict_apply hS]
    rfl
  · intro S hS
    unfold β
    rw [measureReal_def, Measure.sub_apply hS hD.ge_on_compl,
      ENNReal.toReal_sub_of_le (hD.ge_on_compl S) (measure_ne_top _ _),
      Measure.restrict_apply hS, Measure.restrict_apply hS]
    rfl

/-- Hahn splitting for the law of a maximum of seven rows. -/
theorem exists_split {Y : Type*} [MeasurableSpace Y] {ν ξ : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (hle : ξ ≤ (7 : ℝ≥0∞) • ν) :
    ∃ (α β : Measure Y) (D : Set Y),
      MeasurableSet D ∧ IsFiniteMeasure α ∧ IsFiniteMeasure β ∧
      α + ν = β + ξ ∧ α + (6 : ℝ≥0∞) • β ≤ (6 : ℝ≥0∞) • ν ∧ β ≤ ν ∧
      (∀ S : Set Y, MeasurableSet S →
        α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D)) ∧
      (∀ S : Set Y, MeasurableSet S →
        β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ)) := by
  apply split_of_domination
  rw [show (6 : ℝ≥0∞) + 1 = 7 by norm_num]
  exact hle

/-- Hahn splitting for the law of a maximum of eight rows. -/
theorem exists_split_seven {Y : Type*} [MeasurableSpace Y] {ν ξ : Measure Y}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (hle : ξ ≤ (8 : ℝ≥0∞) • ν) :
    ∃ (α β : Measure Y) (D : Set Y),
      MeasurableSet D ∧ IsFiniteMeasure α ∧ IsFiniteMeasure β ∧
      α + ν = β + ξ ∧ α + (7 : ℝ≥0∞) • β ≤ (7 : ℝ≥0∞) • ν ∧ β ≤ ν ∧
      (∀ S : Set Y, MeasurableSet S →
        α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D)) ∧
      (∀ S : Set Y, MeasurableSet S →
        β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ)) := by
  apply split_of_domination
  rw [show (7 : ℝ≥0∞) + 1 = 8 by norm_num]
  exact hle

end JointEntropy
