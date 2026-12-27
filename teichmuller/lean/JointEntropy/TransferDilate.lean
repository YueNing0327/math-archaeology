import JointEntropy.TransferDefs

/-! Dilation of physical sections. A positive factor bijects the entire
set of candidate prefix lengths, including zero. No minimizing cut is chosen. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {a : ℝ}

theorem dilate_ennreal (ha : 0 < a) (A : Set ℝ) :
    volume (dilation a A) = ENNReal.ofReal a * volume A := by
  have hs : dilation a A = (fun x : ℝ => x * a⁻¹) ⁻¹' A := by
    ext x
    simp only [dilation, mem_ofPred_eq, mem_preimage, div_eq_mul_inv]
  rw [hs, Real.volume_preimage_mul_right (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]

theorem dilate_volume (ha : 0 < a) (A : Set ℝ) :
    volume.real (dilation a A) = a * volume.real A := by
  rw [measureReal_def, dilate_ennreal ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    measureReal_def]

theorem dilate_prefix (ha : 0 < a) (t : ℝ) :
    dilation a (Ioo 0 t) = Ioo 0 (a*t) := by
  ext x
  simp only [dilation, mem_ofPred_eq, mem_Ioo, div_pos_iff_of_pos_right ha,
    div_lt_iff₀ ha, mul_comm t a]

private theorem dilate_gap (ha : 0 < a) (A B : Set ℝ) :
    volume.real (dilation a A \ dilation a B) = a * volume.real (A \ B) :=
  dilate_volume ha (A \ B)

/-- The entire infimum scales, not just a chosen representative prefix. -/
theorem dilate_height (ha : 0 < a) (A : Set ℝ) :
    height 0.173 (dilation a A) = a * height 0.173 A := by
  let F := fun B : Set ℝ => fun s : Ici (0:ℝ) =>
    Real.log 2 * volume.real (B \ Ioo 0 s.val) + 0.173 * volume.real (Ioo 0 s.val \ B)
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
    correctedLengthAt 0.173 (dilation a A) = a * correctedLengthAt 0.173 A := by
  unfold correctedLengthAt
  rw [dilate_volume ha, dilate_height ha, mul_left_comm (2 * Real.log 2) a,
    ← mul_neg, mul_div_mul_left _ _ ha.ne', mul_assoc]

theorem dilate_first (ha : 0 < a) (A : Set ℝ) :
    firstHeightAt 0.173 (dilation a A) = a * firstHeightAt 0.173 A := by
  rw [firstHeightAt, firstHeightAt, dilate_volume ha, dilate_height ha, mul_sub]

theorem resize_first (ha : 0 < a) (I : ℝ → Set ℝ) :
    firstRowsAt 0.173 (resize a I) = resize a (firstRowsAt 0.173 I) := by
  funext y
  simp only [firstRowsAt, resize, dilate_first ha, dilate_prefix ha]

end JointEntropy.Grid

