import JointEntropy.CompArea

/-! Bounded truncation of frozen vertical labels. Convergence uses integrability
on the occupied sheet, not unweighted integrability on the row base. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Comp

def clip (n : ℕ) (w : ℝ → ℝ) (y : ℝ) := max (-(n:ℝ)) (min (n:ℝ) (w y))

variable {w : ℝ → ℝ}

theorem clip_measurable (hw : Measurable w) (n : ℕ) : Measurable (clip n w) :=
  measurable_const.max (measurable_const.min hw)

theorem clip_bound (n : ℕ) (w : ℝ → ℝ) (y : ℝ) : |clip n w y| ≤ (n:ℝ) :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (min_le_left _ _)⟩

theorem clip_abs_le (n : ℕ) (w : ℝ → ℝ) (y : ℝ) : |clip n w y| ≤ |w y| := by
  apply abs_le.mpr
  refine ⟨le_max_of_le_right (le_min ?_ (neg_abs_le _)), max_le ?_
    ((min_le_right _ _).trans (le_abs_self _))⟩
  · exact (neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _)
  · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _)

theorem clip_eventually (w : ℝ → ℝ) (y : ℝ) : ∀ᶠ n in atTop, clip n w y = w y := by
  obtain ⟨N,hN⟩ := exists_nat_gt |w y|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : |w y| ≤ (n:ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem clip_integrable (hw : Measurable w) (n : ℕ) : IntegrableOn (clip n w) U := by
  refine Integrable.of_bound (clip_measurable hw n).aestronglyMeasurable (n:ℝ) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact clip_bound n w y

omit [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)] in
theorem clip_weighted (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U))
    (n : ℕ) : Integrable (fun y => volume.real (I y)*clip n w y) (volume.restrict U) := by
  have hl : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  refine hi.mono (hl.mul (clip_measurable hw n)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, norm_mul, Real.norm_eq_abs (clip n w y), Real.norm_eq_abs (w y)]
  exact mul_le_mul_of_nonneg_left (clip_abs_le n w y) (norm_nonneg _)

/-- After Fubini the compensation term is unchanged under clipping.
The varying area integrands have a common integrable bound
1 + 3*(|w| + |midCrossCost|) on the original occupied sheet. -/
theorem clip_limit (hr : 9 ≤ r) (hU : MeasurableSet U) (hS : 0 ≤ S)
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
      (fun n => ∫ z, midRowPrice r (clip n w z.1 - midCrossCost U I z) ∂sheet U I) atTop
      (𝓝 (∫ z, midRowPrice r (w z.1 - midCrossCost U I z) ∂sheet U I)) := by
    apply tendsto_integral_of_dominated_convergence bound
    · exact fun n => (hA' n).2.2.1.aestronglyMeasurable
    · exact hbound
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs]
      refine (abs_midRowPrice_le hr _).trans ?_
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

end JointEntropy.Comp
