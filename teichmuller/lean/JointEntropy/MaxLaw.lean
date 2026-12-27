import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
For an integer exponent n, taking a maximizing row among n+1 independent
samples gives the comparison law without a measurable tie-breaking rank.
-/

open MeasureTheory Set
open scoped ENNReal

namespace JointEntropy

/-- Law of a row with largest height in n+1 independent samples, retaining
the previous row in case of a tie. An arbitrary set receives at least the
probability that all samples lie in it. Lower height sets attain equality. -/
theorem exists_maxLaw_succ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {v : Y → ℝ} (hv : Measurable v) (n : ℕ) :
    ∃ ξ : Measure Y, IsProbabilityMeasure ξ ∧ ξ ≤ ((n : ℝ≥0∞) + 1) • ν ∧
      (∀ S : Set Y, MeasurableSet S → ν.real S ^ (n + 1) ≤ ξ.real S) ∧
      (∀ t : ℝ, ξ.real {y | v y ≤ t} = ν.real {y | v y ≤ t} ^ (n + 1)) := by
  induction n with
  | zero =>
    exact ⟨ν, inferInstance, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ξ, hξ, hdom, hset, hheight⟩ := ih
    let pick : Y × Y → Y := fun z ↦ if v z.2 ≤ v z.1 then z.1 else z.2
    have hmeas : Measurable pick :=
      Measurable.ite (measurableSet_le (hv.comp measurable_snd) (hv.comp measurable_fst))
        measurable_fst measurable_snd
    refine ⟨(ξ.prod ν).map pick, inferInstance, ?_, ?_, ?_⟩
    · -- The selected row belongs to at least one of the two coordinate events.
      refine Measure.le_iff.mpr fun S hS ↦ ?_
      have hsub : pick ⁻¹' S ⊆ (S ×ˢ univ) ∪ (univ ×ˢ S) := by
        intro z hz
        change (if v z.2 ≤ v z.1 then z.1 else z.2) ∈ S at hz
        split at hz
        · exact Or.inl ⟨hz, mem_univ _⟩
        · exact Or.inr ⟨mem_univ _, hz⟩
      rw [Measure.map_apply hmeas hS, Nat.cast_succ, smul_apply, smul_eq_mul,
        add_mul, one_mul]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
      exact add_le_add_left (hdom S) _
    · intro S hS
      have hsub : S ×ˢ S ⊆ pick ⁻¹' S := by
        intro z hz
        change (if v z.2 ≤ v z.1 then z.1 else z.2) ∈ S
        split
        · exact hz.1
        · exact hz.2
      rw [Measure.real_def ((ξ.prod ν).map pick), Measure.map_apply hmeas hS, ← Measure.real_def]
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (hset S hS) measureReal_nonneg).trans
        ((measureReal_prod_prod (μ := ξ) (ν := ν) S S).symm.le.trans (measureReal_mono hsub))
    · intro t
      have heq : pick ⁻¹' {y | v y ≤ t} = {y | v y ≤ t} ×ˢ {y | v y ≤ t} := by
        ext z
        change v (if v z.2 ≤ v z.1 then z.1 else z.2) ≤ t ↔ v z.1 ≤ t ∧ v z.2 ≤ t
        split
        · rename_i h
          exact ⟨fun hz ↦ ⟨hz, h.trans hz⟩, And.left⟩
        · rename_i h
          exact ⟨fun hz ↦ ⟨(le_of_not_ge h).trans hz, hz⟩, And.right⟩
      rw [Measure.real_def, Measure.map_apply hmeas (measurableSet_le hv measurable_const),
        ← Measure.real_def, heq, measureReal_prod_prod, hheight, ← pow_succ]

/-- Upper bound for the law of the maximizing row among n+1 independent
samples, exact on strict superlevel sets even in the presence of ties. -/
theorem exists_maxLaw_upper {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {v : Y → ℝ} (hv : Measurable v) (n : ℕ) :
    ∃ ξ : Measure Y, IsProbabilityMeasure ξ ∧ ξ ≤ ((n : ℝ≥0∞) + 1) • ν ∧
      (∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^(n+1)) ∧
      (∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^(n+1)) := by
  obtain ⟨ξ, hξ, hdom, hset, hheight⟩ := exists_maxLaw_succ ν hv n
  refine ⟨ξ, hξ, hdom, ?_, ?_⟩
  · intro S hS
    rw [le_sub_comm, ← probReal_compl_eq_one_sub hS, ← probReal_compl_eq_one_sub hS]
    exact hset Sᶜ hS.compl
  · intro t
    have heq : {y | t < v y} = {y | v y ≤ t}ᶜ := by
      ext y
      simp
    have hS := measurableSet_le hv (measurable_const (a := t))
    rw [heq, probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS,
      sub_sub_cancel, hheight]

/-- Seven-row comparison law for exponent 6. -/
theorem exists_maxLaw {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {v : Y → ℝ} (hv : Measurable v) :
    ∃ ξ : Measure Y, IsProbabilityMeasure ξ ∧ ξ ≤ (7 : ℝ≥0∞) • ν ∧
      (∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^7) ∧
      (∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^7) := by
  convert exists_maxLaw_upper ν hv 6 using 1
  norm_num

/-- Eight-row comparison law for exponent 7. -/
theorem exists_maxLaw_eight {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {v : Y → ℝ} (hv : Measurable v) :
    ∃ ξ : Measure Y, IsProbabilityMeasure ξ ∧ ξ ≤ (8 : ℝ≥0∞) • ν ∧
      (∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^8) ∧
      (∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^8) := by
  convert exists_maxLaw_upper ν hv 7 using 1
  norm_num

end JointEntropy
