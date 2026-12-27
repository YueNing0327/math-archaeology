import JointEntropy.MidOverlap

/-! A direct estimate by height for the second kernel. Both sides use the
unconditional law, and a null bad set is treated before any normalization. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {p b : ℝ}

/-- The height estimate actually holds with the exact factor p-1. -/
theorem rawT2_volume (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hp : 1 < p) (he : δ.real {y | 0 < v y} = b) :
    rawT2 b p δ v ≤ (p-1)*(∫ y, v y ∂δ) := by
  have hb : 0 ≤ b := by rw [← he]; exact measureReal_nonneg
  rcases hb.eq_or_lt with h | h
  · have hz : rawT2 b p δ v = 0 := by
      unfold rawT2
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hsub : {y | t < v y} ⊆ {y | 0 < v y} := fun _ hy => (mem_Ioi.mp ht).trans hy
      have hz' : level δ v t = 0 :=
        le_antisymm ((measureReal_mono hsub).trans (by rw [he, h])) measureReal_nonneg
      rw [hz', zero_mul]
    rw [hz]
    exact mul_nonneg (sub_nonneg.mpr hp.le) (integral_nonneg hv0)
  obtain ⟨hbad, hi, hV, _⟩ := bad_data hm hv hv0 h he
  have hmono : (∫ t in Ioi (0:ℝ), kernel p (level (badLaw δ v) v t)) ≤
      (p-1) * (∫ y, v y ∂badLaw δ v) := by
    rw [hi.integral_eq_integral_meas_lt (.of_forall hv0), ← integral_const_mul]
    exact integral_mono (kernel_integrable hp hm hi hv0)
      ((level_integrable hm hi hv0).const_mul (p-1)) (fun t => kernel_volume hp (level_mem v t))
  rw [rawT2_eq p hm hv hv0 h he, hV, T2, integral_const_mul, mul_left_comm (p-1) b]
  exact mul_le_mul_of_nonneg_left hmono h.le

theorem mid_kernel_height (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hp : p ∈ Ioc (1:ℝ) 6.21) (he : δ.real {y | 0 < v y} = b) :
    rawT2 b p δ v ≤ 5.21*(∫ y, v y ∂δ) :=
  (rawT2_volume hm hv hv0 hp.1 he).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp.2]) (integral_nonneg hv0))

/-- Keep the entire overlap part of the admissible price. -/
theorem mid_precap {U : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 6.21) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b) :
    cap (rate 0.173) b * (∫ y in U, height 0.173 (I y)) ≤ correctedEntropyAt 0.173 U I := by
  obtain ⟨hT, h⟩ := mid_corrected_allocation hU hS hUs hR hs hI hp hb he
  have hr := (rate_strict_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)).1
  have hc : 0 ≤ cap (rate 0.173) b :=
    le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hr' := ((le_cap_iff hr).mp (le_refl (cap (rate 0.173) b))).1
  exact (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (by linarith only [hr', hb.1]) (by norm_num : (0:ℝ) ≤ 0.81)) hT)).trans
    (h _ ⟨hc,le_rfl⟩)

end JointEntropy

