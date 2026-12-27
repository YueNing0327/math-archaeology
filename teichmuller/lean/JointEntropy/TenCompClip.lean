import JointEntropy.TenCompArea
import JointEntropy.CompClip

/-! Bounded truncation of frozen vertical labels. Convergence uses integrability
on the occupied sheet, not unweighted integrability on the row base. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Ten.Comp

export JointEntropy.Comp (clip clip_abs_le clip_eventually clip_measurable clip_weighted
  clip_integrable clip_bound)

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ} {w : ℝ → ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

/-- After Fubini the compensation term is unchanged under clipping.
The varying area integrands have a common integrable bound
1 + 3*(|w| + |midCrossCost|) on the original occupied sheet. -/
theorem clip_limit (hr : admissible r) (hU : MeasurableSet U) (hS : 0 ≤ S)
    (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U)) :
    Tendsto (fun n => ∫ x, total r (clip n w) (transverse U I x)) atTop
      (𝓝 (∫ x, total r w (transverse U I x))) := by
  have hA := total_area hr hU hS hUs hR hs hI hw hi
  have hA' (n : ℕ) := total_area hr hU hS hUs hR hs hI
    (clip_measurable hw n) (clip_weighted hI hw hi n)
  have hlen := (mid_row_geometry (δ := volume.restrict U) hR hs hI).2.2.1
  have hone : Integrable (fun _ => (1:ℝ)) (sheet U I) :=
    (lift_by_rows (D := U) (w := fun _ => 1) hI hs measurable_const
      (by simpa only [mul_one] using hlen)).1
  have hlabel := (lift_by_rows hI hs hw hi).1
  have hcross := (mid_cross_data hU hS hUs hR hs hI).2.1
  let bound (z : ℝ × ℝ) := 1 + 3*(|w z.1| + |midCrossCost U I z|)
  have hbound : Integrable bound (sheet U I) :=
    hone.add ((hlabel.abs.add hcross.abs).const_mul 3)
  have hlim : Tendsto
      (fun n => ∫ z, price r (clip n w z.1 - midCrossCost U I z) ∂sheet U I) atTop
      (𝓝 (∫ z, price r (w z.1 - midCrossCost U I z) ∂sheet U I)) := by
    apply tendsto_integral_of_dominated_convergence bound
    · exact fun n => (hA' n).2.2.1.aestronglyMeasurable
    · exact hbound
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs]
      refine (abs_price_le hr _).trans ?_
      have hsub := (abs_sub (clip n w z.1) (midCrossCost U I z)).trans
        (add_le_add (clip_abs_le n w z.1) le_rfl)
      unfold bound
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num))
    · filter_upwards with z
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [clip_eventually w z.1] with n hn
      rw [hn]
  simp_rw [hA.2.2.2, fun n => (hA' n).2.2.2]
  exact hlim.add_const _

end JointEntropy.Ten.Comp
