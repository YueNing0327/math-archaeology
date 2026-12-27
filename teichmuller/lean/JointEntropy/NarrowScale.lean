import JointEntropy.NarrowDefs
import JointEntropy.TransferArea
import JointEntropy.TransferScale

/-! The low-dimensional branch uses the original 1/6 displacement.
The geometry of dilations is common to all tariffs: transport the
two-coordinate sheet once and scale the prefix costs exactly. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Narrow

variable {a : ℝ}

theorem finite_resize {I : ℝ → Set ℝ} (a : ℝ) (h : (Set.range I).Finite) :
    (Set.range (resize a I)).Finite := by
  refine (h.image (dilation a)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨I (x/a), mem_range_self _, rfl⟩

private theorem dilate_gap (ha : 0 < a) (A B : Set ℝ) :
    volume.real (dilation a A \ dilation a B) = a * volume.real (A \ B) :=
  dilate_volume ha (A \ B)

/-- The entire infimum scales, not just a chosen representative prefix. -/
theorem dilate_height (ha : 0 < a) (A : Set ℝ) :
    height (1/6) (dilation a A) = a * height (1/6) A := by
  let F := fun B : Set ℝ => fun s : Ici (0:ℝ) =>
    Real.log 2 * volume.real (B \ Ioo 0 s.val) + (1/6) * volume.real (Ioo 0 s.val \ B)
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
    correctedLength (dilation a A) = a * correctedLength A := by
  unfold correctedLength
  rw [dilate_volume ha, dilate_height ha, mul_left_comm (2 * Real.log 2) a,
    ← mul_neg, mul_div_mul_left _ _ ha.ne', mul_assoc]

theorem dilate_first (ha : 0 < a) (A : Set ℝ) :
    firstHeight (dilation a A) = a * firstHeight A := by
  rw [firstHeight, firstHeight, dilate_volume ha, dilate_height ha, mul_sub]

theorem resize_first (ha : 0 < a) (I : ℝ → Set ℝ) :
    firstRows (resize a I) = resize a (firstRows I) := by
  funext y
  simp only [firstRows, resize, dilate_first ha, dilate_prefix ha]

theorem area_vanish {U : Set ℝ} (h : volume U = 0) (P : Low.Tariff) (I : ℝ → Set ℝ) :
    area P U I = 0 := by
  simp [area, sheet, Measure.restrict_eq_zero.mpr h]

theorem area_resize {a : ℝ} (ha : 0 < a) (P : Low.Tariff) (U : Set ℝ) (I : ℝ → Set ℝ) :
    area P (dilation a U) (resize a I) = a^2 * area P U I := by
  unfold area
  rw [← resize_integral ha]
  apply integral_congr_ae
  filter_upwards with z
  rw [resize_transverse, resize, dilate_length ha, dilate_length ha, mul_div_mul_left _ _ ha.ne']

private theorem div_embedding (ha : 0 < a) : MeasurableEmbedding (fun x : ℝ => x/a) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv.measurableEmbedding

/-- Both the physical level and the width of its superlevel set scale by a. -/
theorem level_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (t : ℝ) :
    level (volume.restrict (dilation a U)) (fun y => height (1/6) (resize a I y)) t =
      a * level (volume.restrict U) (fun y => height (1/6) (I y)) (t/a) := by
  have he : {y | t < height (1/6) (resize a I y)} =
      (fun x : ℝ => x/a) ⁻¹' {y | t/a < height (1/6) (I y)} := by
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
    (∫ y in dilation a U, height (1/6) (resize a I y)) =
      a^2*(∫ y in U, height (1/6) (I y)) := by
  simp only [resize, dilate_height ha, integral_const_mul]
  rw [integral_resize ha U (fun y => height (1/6) (I y)), sq, mul_assoc]

/-- The relative level used by the height factor does not change. The
identity also holds at b = 0 by the real division convention. -/
theorem T2_resize (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (p b : ℝ) :
    rawT2 (a*b) p (volume.restrict (dilation a U)) (fun y => height (1/6) (resize a I y)) =
      a^2*rawT2 b p (volume.restrict U) (fun y => height (1/6) (I y)) := by
  let L := level (volume.restrict U) (fun y => height (1/6) (I y))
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

end JointEntropy.Grid.Narrow
