import JointEntropy.LongSide

/-! The one-dimensional first moment of a bounded measurable set is
minimized by the centered interval of the same length. -/
open MeasureTheory Set
namespace Teichmuller

theorem lower_abs_moment {B : Set ℝ} (hm : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ENNReal.ofReal (volume.real B * (volume.real B / 2)) ≤
      ∫⁻ x in B, ENNReal.ofReal (2 * |x|) := by
  let r := volume.real B / 2
  have hr : 0 ≤ r := div_nonneg measureReal_nonneg (by norm_num)
  let I := Ioc (-r) r
  have hI : MeasurableSet I := measurableSet_Ioc
  let f := fun x : ℝ => 2 * |x|
  have hc : Continuous f := continuous_const.mul continuous_id'.abs
  have hfB : IntegrableOn f B volume :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hfI : IntegrableOn f I volume :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcB : IntegrableOn (fun _ => 2*r) B volume := integrableOn_const hb.measure_lt_top.ne
  have hcI : IntegrableOn (fun _ => 2*r) I volume := integrableOn_const measure_Ioc_lt_top.ne
  -- Subtract the boundary value: the signed integrand is negative only inside I.
  have h : (∫ x in I, f x - 2*r) ≤ ∫ x in B, f x - 2*r := by
    rw [← integral_indicator hI, ← integral_indicator hm]
    refine integral_mono ((hfI.sub hcI).integrable_indicator hI)
      ((hfB.sub hcB).integrable_indicator hm) ?_
    intro x
    by_cases hi : x ∈ I
    · have hx : |x| ≤ r := abs_le.mpr ⟨hi.1.le, hi.2⟩
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hi, indicator_of_mem hxB]
      · rw [indicator_of_mem hi, indicator_of_notMem hxB]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hx (by norm_num))
    · have hx : r ≤ |x| := le_of_not_gt fun ht =>
        hi ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩
      by_cases hxB : x ∈ B
      · rw [indicator_of_notMem hi, indicator_of_mem hxB]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx (by norm_num))
      · rw [indicator_of_notMem hi, indicator_of_notMem hxB]
  rw [← ofReal_integral_eq_lintegral_ofReal hfB
    (.of_forall fun x => mul_nonneg (by norm_num) (abs_nonneg x))]
  apply ENNReal.ofReal_le_ofReal
  have hle : -r ≤ r := neg_le_self hr
  rw [integral_sub hfI hcI, integral_sub hfB hcB, setIntegral_const (s := B), smul_eq_mul,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have he : (∫ x in -r..r, f x) = 2 * ((r - -r)^2 / 4) := by
    rw [show f = (fun x : ℝ => 2 * |x|) from rfl,
      intervalIntegral.integral_const_mul, long_abs_center hle rfl]
  rw [he] at h
  unfold r at h
  linarith only [h]

end Teichmuller

