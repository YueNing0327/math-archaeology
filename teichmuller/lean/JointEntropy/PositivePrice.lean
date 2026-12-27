import JointEntropy.BudgetDefs

/-! seven-normal.md §1: dual positive price, including both junctions.
The clipping level is F - 1; no rounding of the optimizer is used. -/

noncomputable section
namespace JointEntropy
open Set Filter

/-- A continuous choice of supporting slopes is the derivative. This
argument also applies at a junction between two smooth pricing regimes. -/
theorem hasDerivAt_of_supporting_slopes {f s : ℝ → ℝ} (hs : Continuous s)
    (h : ∀ u v, s u * (v-u) ≤ f v - f u) (u : ℝ) :
    HasDerivAt f (s u) u := by
  have hu (v : ℝ) : f v - f u ≤ s v * (v-u) := by linarith only [h v u]
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := s) (h := fun _ => s u)
      hs.continuousWithinAt tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_def_field]
      exact (le_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hv))).mpr (hu v)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_def_field]
      exact (div_le_iff_of_neg (sub_neg.mpr (mem_Iio.mp hv))).mpr (h u v)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => s u) (h := s)
      tendsto_const_nhds hs.continuousWithinAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_def_field]
      exact (le_div_iff₀ (sub_pos.mpr (mem_Ioi.mp hv))).mpr (h u v)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [slope_def_field]
      exact (div_le_iff₀ (sub_pos.mpr (mem_Ioi.mp hv))).mpr (hu v)

variable {F a u v : ℝ}

/-- The unrestricted exponential envelope dominates every available line. -/
private theorem affine_exp_bound (ha : 0 ≤ a) (u : ℝ) :
    a*u - ((1+a)*Real.log (1+a) - a) ≤ Real.exp u - 1 - u := by
  have hp : 0 < 1+a := by positivity
  have h := Real.add_one_le_exp (u - Real.log (1+a))
  rw [Real.exp_sub, Real.exp_log hp, le_div_iff₀ hp] at h
  linarith only [h]

/-- The upper-bound half of the maximum formula A(u) in (1). -/
theorem positivePrice_affine_le (ha : a ∈ Icc 0 (F-1)) (u : ℝ) :
    a*u - ((1+a)*Real.log (1+a) - a) ≤ positivePrice F u := by
  have hF : 0 < F := by linarith [ha.1, ha.2]
  unfold positivePrice
  split
  · rename_i hu
    have h := affine_exp_bound ha.1 0
    rw [Real.exp_zero] at h
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos ha.1 hu]
  split
  · exact affine_exp_bound ha.1 u
  · rename_i hu
    have h := affine_exp_bound ha.1 (Real.log F)
    rw [Real.exp_log hF] at h
    linarith only [h, mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr (not_le.mp hu).le)]

/-- Explicit maximizing slope, also when F = 1. -/
def positiveSlope (F u : ℝ) : ℝ := min (F-1) (max (Real.exp u - 1) 0)

theorem positiveSlope_mem (hF : 1 ≤ F) (u : ℝ) : positiveSlope F u ∈ Icc 0 (F-1) :=
  ⟨le_min (sub_nonneg.mpr hF) (le_max_right _ _), min_le_left _ _⟩

theorem positivePrice_slope_eq (hF : 1 ≤ F) (u : ℝ) :
    positivePrice F u =
      positiveSlope F u * u - ((1 + positiveSlope F u) * Real.log (1 + positiveSlope F u)
        - positiveSlope F u) := by
  have hp := zero_lt_one.trans_le hF
  unfold positivePrice positiveSlope
  split
  · rename_i hu
    rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)),
      min_eq_right (sub_nonneg.mpr hF)]
    simp
  rename_i hu
  rw [max_eq_left (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (not_le.mp hu).le))]
  split
  · rename_i h
    rw [min_eq_right (sub_le_sub ((Real.le_log_iff_exp_le hp).mp h) le_rfl),
      add_sub_cancel, Real.log_exp]
    ring
  · rename_i h
    rw [min_eq_left (sub_le_sub ((Real.log_le_iff_le_exp hp).mp (not_le.mp h).le) le_rfl),
      add_sub_cancel]
    ring

theorem positivePrice_attained (hF : 1 ≤ F) (u : ℝ) :
    ∃ a ∈ Icc 0 (F-1), positivePrice F u = a*u - ((1+a)*Real.log (1+a) - a) :=
  ⟨positiveSlope F u, positiveSlope_mem hF u, positivePrice_slope_eq hF u⟩

@[simp] theorem positivePrice_zero (F : ℝ) : positivePrice F 0 = 0 := by simp [positivePrice]

theorem positivePrice_nonneg (hF : 1 ≤ F) (u : ℝ) : 0 ≤ positivePrice F u := by
  simpa using positivePrice_affine_le (a := 0) (F := F) ⟨le_rfl, sub_nonneg.mpr hF⟩ u

theorem positivePrice_le_exp (hF : 1 ≤ F) (u : ℝ) :
    positivePrice F u ≤ Real.exp u - 1 - u := by
  obtain ⟨a, ha, h⟩ := positivePrice_attained hF u
  rw [h]
  exact affine_exp_bound ha.1 u

theorem positivePrice_support (hF : 1 ≤ F) (u v : ℝ) :
    positiveSlope F u * (v-u) ≤ positivePrice F v - positivePrice F u := by
  rw [positivePrice_slope_eq hF u]
  linarith only [positivePrice_affine_le (positiveSlope_mem hF u) v]

theorem positivePrice_convex (hF : 1 ≤ F) : ConvexOn ℝ univ (positivePrice F) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r t hr ht hrt
  simp only [smul_eq_mul]
  obtain ⟨a, ha, h⟩ := positivePrice_attained hF (r*x + t*y)
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left (positivePrice_affine_le ha x) hr,
    mul_le_mul_of_nonneg_left (positivePrice_affine_le ha y) ht,
    congrArg (fun z ↦ z * ((1+a)*Real.log (1+a) - a)) hrt]

theorem positiveSlope_continuous (F : ℝ) : Continuous (positiveSlope F) := by
  unfold positiveSlope
  fun_prop

theorem positivePrice_hasDerivAt (hF : 1 ≤ F) (u : ℝ) :
    HasDerivAt (positivePrice F) (positiveSlope F u) u :=
  hasDerivAt_of_supporting_slopes (positiveSlope_continuous F) (positivePrice_support hF) u

theorem positivePrice_continuous (hF : 1 ≤ F) : Continuous (positivePrice F) :=
  continuous_iff_continuousAt.mpr fun u => (positivePrice_hasDerivAt hF u).continuousAt

theorem positivePrice_mono (hF : 1 ≤ F) : Monotone (positivePrice F) := by
  intro u v huv
  exact sub_nonneg.mp ((mul_nonneg (positiveSlope_mem hF u).1 (sub_nonneg.mpr huv)).trans
    (positivePrice_support hF u v))

theorem positivePrice_slope_le (hF : 1 ≤ F) (huv : u ≤ v) :
    positivePrice F v - positivePrice F u ≤ (F-1)*(v-u) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (positiveSlope_mem hF v).2 (sub_nonneg.mpr huv))
  linarith only [positivePrice_support hF v u]

theorem positiveSlope_mono (F : ℝ) : Monotone (positiveSlope F) := by
  intro x y hxy
  exact min_le_min le_rfl (max_le_max (sub_le_sub (Real.exp_le_exp.mpr hxy) le_rfl) le_rfl)

private theorem positivePrice_superadd_ordered (hF : 1 ≤ F) (hu : 0 ≤ u) (huv : u ≤ v) :
    positivePrice F u + positivePrice F v ≤ positivePrice F (u+v) := by
  have h := positivePrice_support hF u 0
  rw [positivePrice_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_right (positiveSlope_mono F huv) hu,
    positivePrice_support hF v (u+v)]

theorem positivePrice_superadd (hF : 1 ≤ F) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    positivePrice F u + positivePrice F v ≤ positivePrice F (u+v) := by
  rcases le_total u v with h | h
  · exact positivePrice_superadd_ordered hF hu h
  · rw [add_comm, add_comm u v]
    exact positivePrice_superadd_ordered hF hv h

end JointEntropy
end
