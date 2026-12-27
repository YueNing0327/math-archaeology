import JointEntropy.TransferDefs
import JointEntropy.TransferDilate

/-! Second-layer quantities under simultaneous dilation. The real
coordinate change is a measurable embedding, so neither the occupied
base nor its height superlevel sets need extra measurability assumptions. -/

open MeasureTheory Set
namespace JointEntropy.Grid

variable {a : ℝ}

private theorem div_embedding (ha : 0 < a) : MeasurableEmbedding (fun x : ℝ => x/a) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv.measurableEmbedding

theorem map_dilation_restrict (ha : 0 < a) (U : Set ℝ) :
    Measure.map (fun x : ℝ => x/a) (volume.restrict (dilation a U)) =
      ENNReal.ofReal a • volume.restrict U := by
  change Measure.map _ (volume.restrict ((fun x : ℝ => x/a) ⁻¹' U)) = _
  rw [← (div_embedding ha).restrict_map]
  simp only [div_eq_mul_inv, Real.map_volume_mul_right (inv_ne_zero ha.ne'),
    inv_inv, abs_of_pos ha, Measure.restrict_smul]

theorem integral_resize (ha : 0 < a) (U : Set ℝ) (f : ℝ → ℝ) :
    (∫ y in dilation a U, f (y/a)) = a*(∫ x in U, f x) := by
  rw [← (div_embedding ha).integral_map f, map_dilation_restrict ha,
    integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]

/-- Both the physical level and the width of its superlevel set scale by a. -/
theorem level_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (t : ℝ) :
    level (volume.restrict (dilation a U)) (fun y => height 0.173 (resize a I y)) t =
      a * level (volume.restrict U) (fun y => height 0.173 (I y)) (t/a) := by
  have he : {y | t < height 0.173 (resize a I y)} =
      (fun x : ℝ => x/a) ⁻¹' {y | t/a < height 0.173 (I y)} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, resize, dilate_height ha, div_lt_iff₀' ha]
  unfold level
  rw [he, measureReal_def, ← (div_embedding ha).map_apply, map_dilation_restrict ha,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    measureReal_def]

theorem bad_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) :
    badWidth (dilation a U) (resize a I) = a*badWidth U I := by
  simpa only [zero_div, level, badWidth] using level_resize ha U I 0

theorem mass_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) :
    (∫ y in dilation a U, height 0.173 (resize a I y)) =
      a^2*(∫ y in U, height 0.173 (I y)) := by
  simp only [resize, dilate_height ha, integral_const_mul]
  rw [integral_resize ha U (fun y => height 0.173 (I y)), sq, mul_assoc]

/-- The relative level used by the height factor does not change. The
identity also holds at b = 0 by the real division convention. -/
theorem T2_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (p b : ℝ) :
    rawT2 (a*b) p (volume.restrict (dilation a U)) (fun y => height 0.173 (resize a I y)) =
      a^2*rawT2 b p (volume.restrict U) (fun y => height 0.173 (I y)) := by
  let L := level (volume.restrict U) (fun y => height 0.173 (I y))
  let f := fun t => L t * heightFactor p (L t / b)
  have h0 : dilation a (Ioi 0) = Ioi 0 := by
    ext x
    exact div_pos_iff_of_pos_right ha
  have hf := integral_resize ha (Ioi 0) f
  rw [h0] at hf
  simp only [rawT2, level_resize ha U I, mul_div_mul_left _ _ ha.ne', mul_assoc,
    integral_const_mul]
  change a * (∫ t in Ioi (0:ℝ), f (t/a)) = a^2 * (∫ t in Ioi (0:ℝ), f t)
  rw [hf, sq, mul_assoc]

end JointEntropy.Grid

