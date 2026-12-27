import JointEntropy.QuartPlaneDefs

/-! On a grid row, the premium is at most the tent kernel. If the actual
row's displacement is zero, one minimizing cut witnesses zero cost at
every angular price, without a rearrangement of the grid. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Quart

/-- Test the two extreme prefixes simultaneously. -/
theorem premium_le_kernel {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) (X : Set (Fin m)) :
    premium p X ≤ kernel p (frac X) := by
  rw [premium, ← tent_density hp (frac_mem X)]
  refine setIntegral_mono_on
    (minFee_density_integrable hp (strip_measurable X) (strip_sub X))
    (tent_density_integrable hp _) measurableSet_Ioo fun s hs => ?_
  refine mul_le_mul_of_nonneg_right ?_ (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))
  have test {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :=
    minFee_le (strip_measurable X) (strip_sub X) (1-s) s ht
  have h₀ : minFee (strip X) (1-s) s ≤ (1-s) * frac X := by
    simpa [strip_volume] using test (left_mem_Icc.mpr zero_le_one)
  have h₁ := test (right_mem_Icc.mpr zero_le_one)
  rw [sdiff_eq_empty.mpr (strip_sub X), measureReal_empty,
    measureReal_sdiff (strip_sub X) (strip_measurable X) measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo_of_le zero_le_one, strip_volume] at h₁
  rw [tent, le_sub_iff_add_le, le_min_iff]
  constructor <;> linarith only [h₀, h₁]

/-- A vanishing two-price fee forces both directed differences at its
minimizing cut to have length zero. Thus the same cut is free at any prices. -/
private theorem free_cut {A : Set ℝ} (hm : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (hx : ¬ 0 < height 0.173 A) (c d : ℝ) : minFee A c d ≤ 0 := by
  obtain ⟨t, ht, hfee⟩ := minFee_attained hm hs (Real.log 2) 0.173
  rw [minFee_eq_height_of_nonneg hs (by norm_num)] at hfee
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hzero := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hlog.le) (not_lt.mp hx)
  rw [hfee] at hzero
  have ha : 0 ≤ volume.real (A \ Ioo 0 t) := measureReal_nonneg
  have hb : 0 ≤ volume.real (Ioo 0 t \ A) := measureReal_nonneg
  have h₁ : volume.real (A \ Ioo 0 t) = 0 := by
    apply le_antisymm _ ha
    apply nonpos_of_mul_nonpos_right _ hlog
    linarith only [hzero, hb]
  have h₂ : volume.real (Ioo 0 t \ A) = 0 := by
    rw [h₁, mul_zero, zero_add] at hzero
    linarith only [hzero, hb]
  exact (minFee_le hm hs c d ht).trans_eq (by rw [h₁, h₂, mul_zero, mul_zero, add_zero])

theorem premium_free {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) {X : Set (Fin m)}
    (hx : ¬ 0 < height 0.173 (strip X)) : premium p X ≤ 0 := by
  refine setIntegral_nonpos measurableSet_Ioo fun s hs => ?_
  exact mul_nonpos_of_nonpos_of_nonneg (free_cut (strip_measurable X) (strip_sub X) hx _ _)
    (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))

end JointEntropy.Grid.Quart

