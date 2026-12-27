import JointEntropy.MidSheetIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Directed price variation on a shrinking horizontal section. The two
row lengths are genuine Lebesgue lengths, and d = .173 on both sides. -/
namespace JointEntropy
open MeasureTheory Set
variable {A B : Set ℝ}

private theorem delete_d : (0.173:ℝ) ∈ Icc (1/6:ℝ) 0.173 := by norm_num

private theorem delete_fee_bound (A : Set ℝ) :
    0 ≤ feeAt 0.173 A ∧ feeAt 0.173 A ≤ Real.log 2 * volume.real A := by
  have hc : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨hl, hu⟩ := height_at_bounds delete_d A
  exact ⟨mul_nonneg hc.le hl, by rw [feeAt, mul_comm]; exact (le_div_iff₀ hc).mp hu⟩

/-- Compare against the same candidate in both infima. No optimal
prefix needs to be chosen. -/
private theorem delete_fee_sub (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤) :
    feeAt 0.173 A - feeAt 0.173 B ≤
      Real.log 2 * volume.real (A \ B) + 0.173 * volume.real (B \ A) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := prefixHeight_sub_le (rate_bounds delete_d).1 initialRow_integrable initialRow_mem
    (rowIndicator_integrable hA hfa) (rowIndicator_integrable hB hfb)
    (rowIndicator_mem A) (rowIndicator_mem B)
  rw [integral_diffCost_indicator hA hB hfa hfb] at hv
  unfold feeAt height
  rw [displacement_div_eq_prefixHeight hA hfa hc,
    displacement_div_eq_prefixHeight hB hfb hc, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.log 2)).trans_eq ?_
  unfold rate
  field_simp

private theorem delete_cross_fee (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) :
    feeAt 0.173 B - feeAt 0.173 A ≤ 0.173 * (volume.real A - volume.real B) ∧
    feeAt 0.173 A - feeAt 0.173 B ≤ Real.log 2 * (volume.real A - volume.real B) := by
  have hfb := measure_ne_top_of_subset hsub hf
  have h₁ := delete_fee_sub hB hA hfb hf
  have h₂ := delete_fee_sub hA hB hf hfb
  have hlen := measureReal_inter_add_sdiff hB hf
  rw [inter_eq_self_of_subset_right hsub] at hlen
  rw [sdiff_eq_empty.mpr hsub, measureReal_empty] at h₁ h₂
  constructor
  · linarith only [h₁, hlen]
  · linarith only [h₂, congrArg (fun r : ℝ => Real.log 2 * r) hlen]

private theorem delete_cost_eq (A : Set ℝ) :
    midVerticalCost A = feeAt 0.173 A / volume.real A - Real.log (volume.real A) :=
  mid_verticalCost_eq A

/-- On a retained point the corrected negative logarithm can only increase.
The positive length of B is essential, whereas no upper bound on A is needed. -/
theorem mid_delete_cross_mono (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) (hw : 0 < volume.real B) :
    midVerticalCost A ≤ midVerticalCost B := by
  have hle := measureReal_mono hsub hf
  have hl := hw.trans_le hle
  have hc := (delete_cross_fee hA hB hsub hf).2
  have hfee : feeAt 0.173 A - feeAt 0.173 B ≤ volume.real A - volume.real B :=
    hc.trans (mul_le_of_le_one_left (sub_nonneg.mpr hle) (by linarith only [Real.log_two_lt_d9]))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hw hl)
  rw [Real.log_div hw.ne' hl.ne', le_sub_iff_add_le, le_div_iff₀ hl] at hlog
  have hm := div_le_div_of_nonneg_left (delete_fee_bound B).1 hw hle
  rw [delete_cost_eq, delete_cost_eq]
  refine le_trans ?_ (sub_le_sub hm (le_refl _))
  suffices (feeAt 0.173 A - feeAt 0.173 B) / volume.real A ≤
      Real.log (volume.real A) - Real.log (volume.real B) by
    rw [sub_div] at this
    linarith only [this]
  rw [div_le_iff₀ hl]
  linarith only [hfee, hlog]

/-- The two bounds in lower-small §2 before (3), at the price .173.
The zero-length section is included without dividing by its length. -/
theorem mid_delete_cross (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : B ⊆ A) (hf : volume A ≠ ⊤) (ha : volume.real A ≤ 1) :
    let l := volume.real A
    let w := volume.real B
    w * midVerticalCost B - l * midVerticalCost A ≤ (1+0.173)*(l-w) ∧
    w * (midVerticalCost B - midVerticalCost A) ≤ 1.867*(l-w) := by
  intro l w
  have hle : w ≤ l := measureReal_mono hsub hf
  have hgap := sub_nonneg.mpr hle
  have hl₀ : 0 ≤ l := measureReal_nonneg
  have hlog₀ : Real.log l ≤ 0 := Real.log_nonpos hl₀ ha
  have hcA : midVerticalCost A = feeAt 0.173 A / l - Real.log l := delete_cost_eq A
  have hcB : midVerticalCost B = feeAt 0.173 B / w - Real.log w := delete_cost_eq B
  rcases (show 0 ≤ w from measureReal_nonneg).eq_or_lt with hw | hw
  · have hC : 0 ≤ midVerticalCost A := by
      rw [hcA]
      exact sub_nonneg.mpr (hlog₀.trans (div_nonneg (delete_fee_bound A).1 hl₀))
    rw [← hw, zero_mul, zero_mul]
    constructor <;> linarith only [hl₀, mul_nonneg hl₀ hC]
  have hl := hw.trans_le hle
  have hfee : feeAt 0.173 B - feeAt 0.173 A ≤ 0.173*(l-w) :=
    (delete_cross_fee hA hB hsub hf).1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hl hw)
  rw [Real.log_div hl.ne' hw.ne', le_sub_iff_add_le, le_div_iff₀ hw] at hlog
  have hAeq : l * (feeAt 0.173 A / l) = feeAt 0.173 A := mul_div_cancel₀ _ hl.ne'
  have hBeq : w * (feeAt 0.173 B / w) = feeAt 0.173 B := mul_div_cancel₀ _ hw.ne'
  have hAhi : feeAt 0.173 A / l ≤ 0.694 :=
    ((div_le_iff₀ hl).mpr (delete_fee_bound A).2).trans (by linarith only [Real.log_two_lt_d9])
  rw [hcA, hcB]
  constructor
  · linarith only [hfee, hlog, hAeq, hBeq, mul_nonpos_of_nonneg_of_nonpos hgap hlog₀]
  · linarith only [hfee, hlog, hAeq, hBeq, mul_le_mul_of_nonneg_left hAhi hgap]

end JointEntropy

