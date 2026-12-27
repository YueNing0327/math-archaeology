import JointEntropy.GridDefs
import JointEntropy.GridStrip

/-!
# Upper lines pay the exact height kernel

For an upper interval the comparison cut lies either before it or inside it.
In the first case the entire interval is still missing; in the second all
of its left complement has already been included. Thus one of the two
endpoint tests is optimal, also when the upper interval is empty or full.
-/

noncomputable section
namespace JointEntropy.Grid
open Set MeasureTheory Filter

theorem minFee_ae_eq {A B : Set ℝ} (h : A =ᵐ[volume] B) (c d : ℝ) :
    minFee A c d = minFee B c d := by
  unfold minFee
  refine iInf_congr fun t => ?_
  have ht : Ioo (0:ℝ) t.val =ᵐ[volume] Ioo 0 t.val := by filter_upwards with x; rfl
  rw [measureReal_congr (h.diff ht), measureReal_congr (ht.diff h)]

theorem minFee_upper_interval {s v : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    minFee (Ioo (1-v) 1) (1-s) s = tent s v := by
  have hv0 := sub_nonneg.mpr hv.2
  have hv1 := sub_le_self (1:ℝ) hv.1
  have hsub : Ioo (1-v) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hv0
  have hlen : volume.real (Ioo (1-v) 1) = v := by
    rw [Real.volume_real_Ioo_of_le hv1]
    ring
  have hcomp : volume.real (Ioo (0:ℝ) (1-v)) = 1-v := by
    rw [Real.volume_real_Ioo_of_le hv0, sub_zero]
  have ht : tent s v = min ((1-s)*v) (s*(1-v)) := by
    rw [tent, show (1-s)*v = v-s*v by ring, show s*(1-v) = s-s*v by ring,
      ← min_sub_sub_right, min_comm]
  rw [ht]
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h := minFee_le measurableSet_Ioo hsub (1-s) s (left_mem_Icc.mpr zero_le_one)
      simpa [hlen] using h
    · have h := minFee_le measurableSet_Ioo hsub (1-s) s (right_mem_Icc.mpr zero_le_one)
      rw [sdiff_eq_empty.mpr hsub, measureReal_sdiff hsub measurableSet_Ioo
        measure_Ioo_lt_top.ne, Real.volume_real_Ioo_of_le zero_le_one, hlen] at h
      simpa using h
  · obtain ⟨t, _, he⟩ := minFee_attained measurableSet_Ioo hsub (1-s) s
    rw [he]
    have hs0 := sub_nonneg.mpr hs.2
    rcases le_total t (1-v) with h | h
    · have hdiff : Ioo (1-v) 1 \ Ioo 0 t = Ioo (1-v) 1 := by
        refine Subset.antisymm sdiff_subset ?_
        intro x hx
        exact ⟨hx, fun h' => (hx.1.trans h'.2).not_ge h⟩
      rw [hdiff, hlen]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right
        (mul_nonneg hs.1 measureReal_nonneg))
    · have hdiff : Ioo (0:ℝ) (1-v) ⊆ Ioo 0 t \ Ioo (1-v) 1 := by
        intro x hx
        exact ⟨⟨hx.1, hx.2.trans_le h⟩, fun h' => h'.1.not_ge hx.2.le⟩
      have hgap := measureReal_mono (μ := volume) hdiff
        (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
      rw [hcomp] at hgap
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hgap hs.1).trans
        (le_add_of_nonneg_left (mul_nonneg hs0 measureReal_nonneg)))

/-- Every upper line has exactly the terminal-interval charge, including
both the zero-width and unit-width cases. -/
theorem premium_upper {m : ℕ} {p : ℝ} {A : Set (Fin m)} [NeZero m]
    (hp : 1 < p) (h : IsUpperSet A) : premium p A = kernel p (frac A) := by
  rw [premium, ← tent_density hp (frac_mem A)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [minFee_ae_eq (strip_upper h), minFee_upper_interval (Ioo_subset_Icc_self hs) (frac_mem A)]

end JointEntropy.Grid
end
