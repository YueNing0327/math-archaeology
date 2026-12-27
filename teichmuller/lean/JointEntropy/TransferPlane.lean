import JointEntropy.MidProjection
import JointEntropy.TransferArea
import JointEntropy.TransferScale

/-! Remove the unit-row-mass restriction by scaling both coordinates.
The empty base is handled without introducing a reciprocal. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace JointEntropy.Grid
variable {r p z : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

def planeNet (r p z : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let l := volume.real U
  let b := badWidth U I
  let v := fun y => height 0.173 (I y)
  l^2-area r U I - midShortH p z * (l^2-area r U (firstRowsAt 0.173 I)) +
    midShortD p z*b^2 - midShortH₂ p z * rawT2 b p (volume.restrict U) v +
    midShortS p z*(∫ y in U, v y)

private theorem scale_sub {a : ℝ} (ha : 0 < a) (h : U ⊆ Ioo 0 1) :
    dilation a U ⊆ Ioo 0 a := by
  intro y hy
  have ht := h (show y/a ∈ U from hy)
  exact ⟨(div_pos_iff_of_pos_right ha).mp ht.1, (div_lt_one ha).mp ht.2⟩

theorem plane_unscaled
    (hU : MeasurableSet U) (hUs : U ⊆ Ioo 0 1)
    (hs : ∀ y, I y ⊆ Ioo 0 1)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hz : 0 < z) :
    0 ≤ planeNet r p z U I ∧ area r U I ≤ (volume.real U)^2 + (badWidth U I)^2 := by

  by_cases hu : volume U = 0
  · simp [planeNet,area_vanish hu,badWidth, Measure.restrict_eq_zero.mpr hu,
      measureReal_def,hu,rawT2,level]
  have hf : volume U ≠ ⊤ := ((measure_mono hUs).trans_lt (by simp)).ne
  have hl : 0 < volume.real U := ENNReal.toReal_pos hu hf
  let a := (volume.real U)⁻¹
  have ha : 0 < a := inv_pos.mpr hl
  have hal : a * volume.real U = 1 := inv_mul_cancel₀ hl.ne'
  have hU' : MeasurableSet (dilation a U) := (measurable_id'.div_const a) hU
  have he : volume (dilation a U) = 1 := by
    rw [dilate_ennreal ha, ← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul ha.le,
      ← measureReal_def, hal, ENNReal.ofReal_one]
  have hI' : MeasurableSet {z : ℝ × ℝ | z.2 ∈ resize a I z.1} :=
    ((measurable_fst.div_const a).prodMk (measurable_snd.div_const a)) hI
  have hs' : ∀ y, resize a I y ⊆ Ioo 0 a := fun y => scale_sub ha (hs (y/a))
  have hp' : IsProbabilityMeasure ((volume : Measure ℝ).restrict (dilation a U)) :=
    ⟨by rw [Measure.restrict_apply_univ, he]⟩
  have hprice : midAreaPrice r (dilation a U) (resize a I) = a^2 * area r U I :=
    (midAreaPrice_eq_log_ratio r hs' hI').trans (area_resize ha r U I)
  have hd : (0.173:ℝ) ∈ Icc (1/6:ℝ) 0.173 := by norm_num
  have hprice' : midAreaPrice r (dilation a U) (firstRowsAt 0.173 (resize a I)) =
      a^2 * area r U (firstRowsAt 0.173 I) := by
    refine (midAreaPrice_eq_log_ratio r (firstRowsAt_bounded hd ha.le hs')
      (firstRowsAt_graph hd ha.le hs' hI')).trans ?_
    change area r _ _ = _
    rw [resize_first ha, area_resize ha]
  have h := mid_plane hU' he ha.le (scale_sub ha hUs) ha.le hs' hI' hr hp hz
    (b := badWidth (dilation a U) (resize a I)) rfl
  have ht := mid_projection hU' he ha.le (scale_sub ha hUs) ha.le hs' hI' hr
  have hlen : a^2 * volume.real U^2 = 1 := by rw [← mul_pow, hal, one_pow]
  constructor
  · dsimp only [midPlaneBalance] at h
    rw [hprice, hprice', bad_resize ha, mass_resize ha, T2_resize ha] at h
    apply nonneg_of_mul_nonneg_right _ (pow_pos ha 2)
    refine h.trans_eq ?_
    dsimp only [planeNet]
    linear_combination -(1-midShortH p z) * hlen
  · change midAreaPrice r (dilation a U) (resize a I) ≤
      1 + badWidth (dilation a U) (resize a I) ^ 2 at ht
    rw [hprice, bad_resize ha, mul_pow, ← hlen, ← mul_add] at ht
    exact le_of_mul_le_mul_left ht (pow_pos ha 2)
end JointEntropy.Grid
