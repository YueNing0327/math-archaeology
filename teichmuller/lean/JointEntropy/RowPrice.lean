import JointEntropy.NegativePrice
import JointEntropy.CutPsi

/-! Pointwise prices for the original and first-layer areas of seven-next §3.
The arguments use the same positive and negative prices on every row. -/

noncomputable section
namespace JointEntropy
open Set

def rowPrice (q t₀ u : ℝ) : ℝ :=
  1 + u + positivePrice 1.776 u - negativePrice q t₀ 3.32 (-u)

variable {q t₀ T u v f : ℝ}

theorem rowPrice_continuous (hq : q ∈ Icc (0.774 : ℝ) 0.776) (t₀ : ℝ) :
    Continuous (rowPrice q t₀) := by
  have hp := positivePrice_continuous (by norm_num : (1 : ℝ) ≤ 1.776)
  have hn := negativePrice_continuous (by linarith [hq.1] : 0 ≤ q)
    (by norm_num : (0 : ℝ) < 3.32) t₀
  exact ((continuous_const.add continuous_id').add hp).sub (hn.comp continuous_id'.neg)

theorem rowPrice_mono (hq : q ∈ Icc (0.774 : ℝ) 0.776) (t₀ : ℝ) :
    Monotone (rowPrice q t₀) := by
  intro u v huv
  unfold rowPrice
  exact sub_le_sub (add_le_add (add_le_add_right huv 1) (positivePrice_mono (by norm_num) huv))
    (negativePrice_mono (by linarith [hq.1]) (by norm_num) t₀ (neg_le_neg huv))

private theorem negative_gap (hq : q ∈ Icc (0.774 : ℝ) 0.776) (t₀ : ℝ) (huv : u ≤ v) :
    negativePrice q t₀ 3.32 v - negativePrice q t₀ 3.32 u ≤ 0.776*(v-u) :=
  (negativePrice_slope_le (by linarith [hq.1] : 0 ≤ q) (by norm_num : (0:ℝ) < 3.32)
    t₀ huv).trans (mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr huv))

/-- On crossing zero the two premiums are paid on disjoint portions of
the step, so their slope caps do not add. -/
theorem rowPrice_slope_le (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (huv : u ≤ v) : rowPrice q t₀ v - rowPrice q t₀ u ≤ 1.776*(v-u) := by
  have hn (x : ℝ) (hx : x ≤ 0) := negativePrice_of_nonpos (by linarith [hq.1] : 0 ≤ q)
    (by norm_num : (0 : ℝ) < 3.32) (by linarith : 0 ≤ t₀) hx
  unfold rowPrice
  rcases le_total 0 u with hu | hu
  · rw [hn _ (neg_nonpos.mpr hu), hn _ (neg_nonpos.mpr (hu.trans huv))]
    linarith only [positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.776) huv]
  rw [show positivePrice 1.776 u = 0 by simp [positivePrice, hu]]
  rcases le_total v 0 with hv | hv
  · rw [show positivePrice 1.776 v = 0 by simp [positivePrice, hv]]
    linarith only [negative_gap hq t₀ (neg_le_neg huv)]
  rw [hn _ (neg_nonpos.mpr hv)]
  have h₁ := positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.776) hv
  have h₂ := negative_gap hq t₀ (neg_nonneg.mpr hu)
  rw [positivePrice_zero] at h₁
  rw [hn _ le_rfl] at h₂
  linarith only [h₁, h₂]

theorem rowPrice_lower (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    {u T : ℝ} (hT : 0 ≤ T) : rowPrice q t₀ u - 1.776*T ≤ rowPrice q t₀ (u-T) := by
  linarith only [rowPrice_slope_le hq ht₀ (sub_le_self u hT)]

theorem abs_rowPrice_le (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀) (u : ℝ) :
    |rowPrice q t₀ u| ≤ 1 + 3*|u| := by
  have hzero : rowPrice q t₀ 0 = 1 := by
    simp [rowPrice, negativePrice_eq_zero (by linarith [hq.1] : 0 ≤ q)
      (by norm_num : (0 : ℝ) < 3.32) (by linarith : 0 ≤ t₀)]
  rw [abs_le]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    constructor <;> linarith only [h, hzero, rowPrice_mono hq t₀ h, rowPrice_slope_le hq ht₀ h]
  rw [abs_of_nonneg h]
  constructor <;> linarith only [h, hzero, rowPrice_mono hq t₀ h, rowPrice_slope_le hq ht₀ h]

/-- Original area: apply at U = 2 log(2) v/l - log l and T = -log L.
No sign assumption is needed on U. -/
theorem original_price_le (hq : q ∈ Icc (0.774 : ℝ) 0.776) (hT : 0 ≤ T) (U : ℝ) :
    rowPrice q t₀ (U-T) ≤ 1+U+positivePrice 1.776 U-T := by
  unfold rowPrice
  have hp := positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.776) (sub_le_self U hT)
  have hn := negativePrice_nonneg (by linarith [hq.1] : 0 ≤ q)
    (by norm_num : (0:ℝ) < 3.32) t₀ (-(U-T))
  linarith only [hp, hn]

/-- Below one the negative price is exactly zero. Above one the capped
potential is the ordinary psi, so the exponential estimate applies. -/
theorem negativePrice_log_le (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (hf : 0 < f) :
    f * negativePrice q t₀ 3.32 (Real.log f) ≤ 0.776 * cutPsi 1.776 f := by
  rcases le_total f 1 with h | h
  · rw [negativePrice_of_nonpos (by linarith [hq.1] : 0 ≤ q) (by norm_num)
      (by linarith : 0 ≤ t₀) (Real.log_nonpos hf.le h), mul_zero]
    exact mul_nonneg (by norm_num) (cutPsi_nonneg (by norm_num) hf.le)
  rw [cutPsi_right (by norm_num) h, psi]
  have he := negativePrice_seven_le hq ht₀ (Real.log f)
  rw [Real.exp_neg, Real.exp_log hf] at he
  linarith only [mul_le_mul_of_nonneg_left he hf.le, mul_inv_cancel₀ hf.ne']

/-- First-layer price deficit. Shifting by T costs at most 1.776 T. -/
theorem first_price_ge (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (hf : 0 < f) (hT : 0 ≤ T) :
    1-f*rowPrice q t₀ (-Real.log f-T) ≤ 1.776*(cutPsi 1.776 f + f*T) := by
  have hd := rowPrice_lower (u := -Real.log f) hq ht₀ hT
  have hb := negativePrice_log_le hq ht₀ hf
  unfold rowPrice at hd ⊢
  rw [neg_neg] at hd
  unfold cutPsi psi at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hd hf.le]

end JointEntropy
end
