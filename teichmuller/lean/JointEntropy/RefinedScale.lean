import JointEntropy.RefinedDefs
import JointEntropy.TransferArea
import JointEntropy.TransferScale

/-! Preserve both physical scale factors in a single selected charge.
The majorant K is unchanged: the normalized level length is invariant,
including when the bad width vanishes. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Refined

variable {a : ℝ}

private theorem dilate_gap (ha : 0 < a) (A B : Set ℝ) :
    volume.real (dilation a A \ dilation a B) = a * volume.real (A \ B) :=
  dilate_volume ha (A \ B)

/-- The entire infimum scales, not just a chosen representative prefix. -/
theorem dilate_height (ha : 0 < a) (A : Set ℝ) :
    height 0.157 (dilation a A) = a * height 0.157 A := by
  let F := fun B : Set ℝ => fun s : Ici (0:ℝ) =>
    Real.log 2 * volume.real (B \ Ioo 0 s.val) + 0.157 * volume.real (Ioo 0 s.val \ B)
  let e : Ici (0:ℝ) → Ici (0:ℝ) := fun s => ⟨a*s.val, mul_nonneg ha.le s.property⟩
  have honto : Surjective e := by
    intro s
    exact ⟨⟨s.val/a, div_nonneg s.property ha.le⟩, Subtype.ext (mul_div_cancel₀ _ ha.ne')⟩
  have he (s : Ici (0:ℝ)) : F (dilation a A) (e s) = a * F A s := by
    dsimp only [F,e]
    rw [← dilate_prefix ha, dilate_gap ha, dilate_gap ha]
    ring
  change (⨅ s, F (dilation a A) s) / (2*Real.log 2) =
    a * ((⨅ s, F A s) / (2*Real.log 2))
  rw [← honto.iInf_comp (F (dilation a A)), ← mul_div_assoc, Real.mul_iInf_of_nonneg ha.le]
  exact congrArg (fun t : ℝ => t / (2*Real.log 2)) (iInf_congr he)

theorem dilate_length (ha : 0 < a) (A : Set ℝ) :
    correctedLengthAt 0.157 (dilation a A) = a * correctedLengthAt 0.157 A := by
  unfold correctedLengthAt
  rw [dilate_volume ha, dilate_height ha, mul_left_comm (2 * Real.log 2) a,
    ← mul_neg, mul_div_mul_left _ _ ha.ne', mul_assoc]

theorem dilate_first (ha : 0 < a) (A : Set ℝ) :
    firstHeightAt 0.157 (dilation a A) = a * firstHeightAt 0.157 A := by
  rw [firstHeightAt, firstHeightAt, dilate_volume ha, dilate_height ha, mul_sub]

theorem resize_first (ha : 0 < a) (I : ℝ → Set ℝ) :
    firstRowsAt 0.157 (resize a I) = resize a (firstRowsAt 0.157 I) := by
  funext y
  simp only [firstRowsAt, resize, dilate_first ha, dilate_prefix ha]

theorem area_vanish {U : Set ℝ} (h : volume U = 0) (I : ℝ → Set ℝ) :
    Six.area U I = 0 := by
  simp [Six.area, sheet, Measure.restrict_eq_zero.mpr h]

theorem area_resize {a : ℝ} (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) :
    Six.area (dilation a U) (resize a I) = a^2 * Six.area U I := by
  unfold Six.area
  rw [← resize_integral ha]
  apply integral_congr_ae
  filter_upwards with z
  rw [resize_transverse, resize, dilate_length ha, dilate_length ha, mul_div_mul_left _ _ ha.ne']

private theorem div_embedding (ha : 0 < a) : MeasurableEmbedding (fun x : ℝ => x/a) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv.measurableEmbedding

/-- Both the physical level and the width of its superlevel set scale by a. -/
theorem level_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (t : ℝ) :
    level (volume.restrict (dilation a U)) (fun y => height 0.157 (resize a I y)) t =
      a * level (volume.restrict U) (fun y => height 0.157 (I y)) (t/a) := by
  have he : {y | t < height 0.157 (resize a I y)} =
      (fun x : ℝ => x/a) ⁻¹' {y | t/a < height 0.157 (I y)} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, resize, dilate_height ha, div_lt_iff₀' ha]
  unfold level
  rw [he, measureReal_def, ← (div_embedding ha).map_apply, map_dilation_restrict ha,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    measureReal_def]

theorem bad_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) :
    Six.badWidth (dilation a U) (resize a I) = a*Six.badWidth U I := by
  simpa only [zero_div, level, Six.badWidth] using level_resize ha U I 0

theorem mass_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) :
    (∫ y in dilation a U, height 0.157 (resize a I y)) =
      a^2*(∫ y in U, height 0.157 (I y)) := by
  simp only [resize, dilate_height ha, integral_const_mul]
  rw [integral_resize ha U (fun y => height 0.157 (I y)), sq, mul_assoc]

/-- No regularity or monotonicity condition on K is needed here. -/
theorem charge_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (K : ℝ → ℝ) (b : ℝ) :
    rawCharge K (a*b) (volume.restrict (dilation a U)) (fun y => height 0.157 (resize a I y)) =
      a^2*rawCharge K b (volume.restrict U) (fun y => height 0.157 (I y)) := by
  let L := level (volume.restrict U) (fun y => height 0.157 (I y))
  let f := fun t => b * K (L t / b)
  have h0 : dilation a (Ioi 0) = Ioi 0 := by
    ext x
    exact div_pos_iff_of_pos_right ha
  have hf := integral_resize ha (Ioi 0) f
  rw [h0] at hf
  unfold rawCharge
  simp only [level_resize ha U I, mul_div_mul_left _ _ ha.ne', mul_assoc]
  rw [integral_const_mul]
  change a * (∫ t in Ioi (0:ℝ), f (t/a)) = a^2 * (∫ t in Ioi (0:ℝ), f t)
  rw [hf, sq, mul_assoc]

end JointEntropy.Grid.Refined
