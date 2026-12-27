import JointEntropy.MinAxisDefs2
import JointEntropy.MinAxisRank
import JointEntropy.MinAxisTile
import JointEntropy.CrossFloor

/-! min-coordinate §§2–4. In a normalized row, the full position rank
is the row length plus all the holes below the current point. Clipping
the holes at 1 leaves every occupied cell above 1 in the upper tail. -/

open MeasureTheory Set
namespace JointEntropy.Grid.MinAxis
open JointEntropy.Cross

variable {m : ℕ} {X : Set (Fin m)} {x y : ℝ} {i : Fin m}

private theorem split_length (hx : 0 < x) (X : Set (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    nlen x X + holes (stretch x X) t = t + volume.real (stretch x X ∩ Ioi t) := by
  let U := stretch x X
  have h₀ := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 t)
    (stretch_meas x X) measure_Ioo_lt_top.ne
  have h₁ := measureReal_inter_add_sdiff (t := Ioc 0 t) measurableSet_Ioc (stretch_finite hx X)
  have hsub : U \ Ioc 0 t = U ∩ Ioi t := by
    ext w
    exact ⟨fun hw => ⟨hw.1, not_le.mp (fun hle => hw.2 ⟨stretch_sub hx X hw.1, hle⟩)⟩,
      fun hw => ⟨hw.1, fun hw' => hw.2.not_ge hw'.2⟩⟩
  have he : volume.real (U ∩ Ioo 0 t) = volume.real (U ∩ Ioc 0 t) :=
    measureReal_congr (Filter.EventuallyEqSet.rfl.inter Ioo_ae_eq_Ioc)
  unfold U at hsub he
  rw [hsub, ← he, stretch_volume hx] at h₁
  rw [inter_comm, Real.volume_real_Ioo_of_le ht] at h₀
  unfold holes
  linarith only [h₀,h₁]

theorem rank_lower (hx : 0 < x) (hi : i ∈ X) (hy : y ∈ tile x i) :
    nlen x X + holes (stretch x X) (min y 1) ≤ rank X i / x := by
  have hy' : y*x ∈ segment i := by simpa [tile, dilation] using hy
  have ht : stretch x X ∩ Ioi y = dilation x⁻¹ (strip X ∩ Ioi (y*x)) := by
    ext w
    simp only [stretch, dilation, mem_ofPred_eq, mem_inter_iff, mem_Ioi, div_inv_eq_mul,
      mul_lt_mul_iff_left₀ hx]
  have hh : holes (stretch x X) (min y 1) ≤ holes (stretch x X) y :=
    measureReal_mono (sdiff_subset_sdiff_left (Ioo_subset_Ioo_right (min_le_left _ _)))
      (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  refine (add_le_add le_rfl hh).trans_eq ?_
  rw [split_length hx X (tile_sub hx i hy).le, ht, dilate_volume (inv_pos.mpr hx),
    rank_eq hi hy', add_div, mul_div_cancel_right₀ _ hx.ne', div_eq_inv_mul]

theorem rank_out (hx : 0 < x) (hi : i ∈ X) (hy : y ∈ tile x i) (hy' : 1 < y) :
    1 + volume.real (stretch x X ∩ Ioi 1) ≤ rank X i / x := by
  have h := rank_lower hx hi hy
  rwa [min_eq_right hy'.le, split_length hx X zero_le_one] at h

/-- The remote region has no reciprocal credit reserved for a reached
row. For a long row below the cutoff the allowance is zero, paid by
the nonnegative ratio surplus from the reached estimate. -/
theorem remote_gain {x y l r L b : ℝ} (hx : 0 < x) (hi : i ∈ X) (hy : y ∈ tile x i)
    (hl : 0 < l) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 0.71) (hL : b ≤ L) :
    allowance b (nlen x X) (volume.real (stretch x X ∩ Ioi 1)) (stretch x X) y ≤
      (rank X i/x)/l + L/nlen x X + max 1 l/r - 3 := by
  have hs : 0 < nlen x X := div_pos
    (div_pos (Nat.cast_pos.mpr ((ncard_pos X.toFinite).mpr ⟨i,hi⟩))
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))) hx
  have hb0 := hr.trans_le hrb
  have pass {q : ℝ} (hq : q ≤ rank X i/x) :
      q/l + b/nlen x X + max 1 l/b - 3 ≤ (rank X i/x)/l + L/nlen x X + max 1 l/r - 3 :=
    sub_le_sub (add_le_add (add_le_add (div_le_div_of_nonneg_right hq hl.le)
      (div_le_div_of_nonneg_right hL hs.le))
      (div_le_div_of_nonneg_left (zero_le_one.trans (le_max_left _ _)) hr hrb)) le_rfl
  rw [allowance]
  by_cases h : nlen x X ≤ 1
  · rw [ite_eq_left h]
    have hw : holes (stretch x X) (min y 1) ≤ 1 := by
      have hsub : Ioo 0 (min y 1) \ stretch x X ⊆ Ioo 0 1 :=
        sdiff_subset.trans (Ioo_subset_Ioo_right (min_le_right _ _))
      exact (measureReal_mono hsub measure_Ioo_lt_top.ne).trans (by norm_num [Real.volume_real_Ioo])
    exact (Cross.remote hl ⟨hs,h⟩ ⟨hb0,hb⟩ measureReal_nonneg
      (show nlen x X + holes (stretch x X) (min y 1) ≤ 2 by linarith only [h, hw])).trans
      (pass (rank_lower hx hi hy))
  rw [ite_eq_right h]
  by_cases hy' : 1 < y
  · rw [ite_eq_left hy']
    exact (Cross.long_point hb0 hl measureReal_nonneg (not_le.mp h).le).trans
      (pass (rank_out hx hi hy hy'))
  rw [ite_eq_right hy']
  have hrL := hrb.trans hL
  have hrank := div_le_div_of_nonneg_right (rank_ge X i) hx.le
  have hreach := Cross.reached hl hs hr hrL
  rw [ite_eq_right h] at hreach
  exact ((add_nonneg le_rfl (sub_nonneg.mpr (one_div_le_one_div_of_le hr hrL))).trans
    hreach).trans (sub_le_sub (add_le_add (add_le_add
      (div_le_div_of_nonneg_right hrank hl.le) le_rfl) le_rfl) le_rfl)

end JointEntropy.Grid.MinAxis
