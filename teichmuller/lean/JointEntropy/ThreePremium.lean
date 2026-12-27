import JointEntropy.ThreeDefs
import JointEntropy.GridUpperFee
import JointEntropy.GridPrefix

/-! In a connected grid line, intervals containing the origin are genuine
prefixes up to a null set. Otherwise, the two extreme prefix tests already
yield the height kernel, without an upper-set assumption. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Three

variable {m : ℕ} {p : ℝ} {X : Set (Fin m)}

private theorem prefix_free (p : ℝ) (hX : IsLowerSet X) : premium p X = 0 := by
  have hsub : Ioo 0 (frac X) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (frac_mem X).2
  rw [premium]
  refine Eq.trans ?_ (integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioo 0 1)))
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [minFee_ae_eq (strip_lower hX)]
  have he : minFee (Ioo 0 (frac X)) (1-s) s = 0 := by
    refine le_antisymm ?_ ?_
    · simpa using minFee_le measurableSet_Ioo hsub (1-s) s (frac_mem X)
    · obtain ⟨t, _, ht⟩ := minFee_attained measurableSet_Ioo hsub (1-s) s
      rw [ht]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) measureReal_nonneg)
        (mul_nonneg hs.1.le measureReal_nonneg)
  rw [he, zero_mul]

theorem premium_empty (p : ℝ) : premium p (∅ : Set (Fin m)) = 0 :=
  prefix_free p isLowerSet_empty

private theorem endpoints (X : Set (Fin m)) (s : ℝ) :
    minFee (strip X) (1-s) s ≤ tent s (frac X) := by
  have h {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) := minFee_le (strip_measurable X) (strip_sub X) (1-s) s hu
  rw [tent, ← min_sub_sub_right]
  apply le_min
  · have hc := h (right_mem_Icc.mpr zero_le_one)
    rw [sdiff_eq_empty.mpr (strip_sub X), measureReal_sdiff (strip_sub X)
      (strip_measurable X) measure_Ioo_lt_top.ne, Real.volume_real_Ioo_of_le zero_le_one,
      strip_volume, measureReal_empty] at hc
    exact hc.trans_eq (by ring)
  · have hz : minFee (strip X) (1-s) s ≤ (1-s)*frac X := by
      simpa [strip_volume] using h (left_mem_Icc.mpr zero_le_one)
    exact hz.trans_eq (by ring)

private theorem premium_kernel (hp : 1 < p) (X : Set (Fin m)) :
    premium p X ≤ kernel p (frac X) := by
  rw [premium, ← tent_density hp (frac_mem X)]
  refine setIntegral_mono_on
    (minFee_density_integrable hp (strip_measurable X) (strip_sub X))
    (tent_density_integrable hp _) measurableSet_Ioo fun s hs => ?_
  exact mul_le_mul_of_nonneg_right (endpoints X s)
    (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))

theorem premium_cap [NeZero m] (hp : 1 < p) (hX : spanOK X) :
    premium p X ≤ frac X * eta p X ∧ 0 ≤ eta p X := by
  by_cases h : 0 ∈ X
  · have hl : IsLowerSet X := fun _ j hij hj => hX.2.out h hj ⟨Fin.zero_le j, hij⟩
    simp only [eta, ite_eq_left h, prefix_free p hl, mul_zero, le_refl, and_self]
  have hx : 0 < frac X := div_pos
    (Nat.cast_pos.mpr ((ncard_pos X.toFinite).mpr hX.1)) (Nat.cast_pos.mpr (NeZero.pos m))
  have he : frac X * heightFactor p (frac X) = kernel p (frac X) := by
    rw [heightFactor, kernel, ← mul_assoc, mul_div_cancel₀ _ hx.ne']
  rw [eta, ite_eq_right h, he]
  exact ⟨premium_kernel hp X,
    nonneg_of_mul_nonneg_right (he.symm ▸ kernel_nonneg hp (frac_mem X)) hx⟩

end JointEntropy.Grid.Three
