import JointEntropy.HexAllocationRaw
import JointEntropy.HexLargeEntropyBase

/-! Application of the reward allocation to the actual measurable sheet.
The integrated good and bad row terms on the left have their unconditioned
masses; only the column occupancy in the reward uses the bad law. -/
open MeasureTheory Set
namespace JointEntropy.Hex

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R S b L P a m md mg J e : ℝ}

private theorem actual_row_width (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (y : ℝ) :
    (∫ x in Ioo 0 R, rows I y x) = volume.real (I y) := by
  have hm : MeasurableSet (I y) := measurable_prodMk_left hI
  unfold rows rowIndicator
  rw [integral_indicator hm, setIntegral_const, measureReal_restrict_apply hm,
    inter_eq_self_of_subset_left (hs y), smul_eq_mul, mul_one]

/-- The entropy budget needs no finite-range assumption on the rows. -/
theorem large_entropy_measurable
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (he : Grid.Six.badWidth U I = b) (ha : Allocation b L P a m md mg J e) :
    let ν := (volume : Measure ℝ).restrict U
    let v := fun y => height 0.157 (I y)
    let B := {y | 0 < v y}
    J*(∫ y in U, v y) + b*e*(∫ y in Bᶜ, volume.real (I y) ∂ν) -
      e*(1-b)*(∫ y in B, volume.real (I y) - 2*v y ∂ν) +
      b*(∫ x in Ioo 0 R, reward a m (occ (badLaw ν v) (rows I) x)) ≤
      L*correctedEntropyAt 0.157 U I + extra b md mg R U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hf := rows_measurable hI
  have hf01 (y : ℝ) := rowIndicator_binary (I y)
  have hr : 0 ≤ ρ := by unfold ρ rate; positivity
  obtain ⟨hm,hv,hv0,hg⟩ := initial_data (δ := volume.restrict U) hr hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 0.157))
  have h := allocation_raw (δ := volume.restrict U) he hf hf01 hm hv hv0 hg ha
  simp_rw [actual_row_width hs hI] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (bounded_entropy hU hS hUs hR hs hI) ha.hL) le_rfl)

theorem large_entropy
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (_hf : (range I).Finite) (he : Grid.Six.badWidth U I = b) (ha : Allocation b L P a m md mg J e) :
    let ν := (volume : Measure ℝ).restrict U
    let v := fun y => height 0.157 (I y)
    let B := {y | 0 < v y}
    J*(∫ y in U, v y) + b*e*(∫ y in Bᶜ, volume.real (I y) ∂ν) -
      e*(1-b)*(∫ y in B, volume.real (I y) - 2*v y ∂ν) +
      b*(∫ x in Ioo 0 R, reward a m (occ (badLaw ν v) (rows I) x)) ≤
      L*correctedEntropyAt 0.157 U I + extra b md mg R U I :=
  large_entropy_measurable hU hlen hS hUs hR hs hI he ha

end JointEntropy.Hex
