import JointEntropy.MidPrice
import JointEntropy.CutPsi

/-! Common row price for the middle-dimensional range r ≥ 9. The slope
estimate uses only the actual minimum defining midB, even at its switches. -/
noncomputable section
namespace JointEntropy
open Set

def midRowPrice (r u : ℝ) : ℝ :=
  1 + u + positivePrice 1.377 u - midB r (-u)

variable {r u v T f : ℝ}

theorem midRowPrice_continuous (hr : 9 ≤ r) : Continuous (midRowPrice r) := by
  have hp := positivePrice_continuous (by norm_num : (1 : ℝ) ≤ 1.377)
  exact ((continuous_const.add continuous_id').add hp).sub
    ((midB_continuous hr).comp continuous_id'.neg)

theorem midRowPrice_mono (hr : 9 ≤ r) : Monotone (midRowPrice r) := by
  intro u v h
  exact sub_le_sub (add_le_add (add_le_add_right h 1) (positivePrice_mono (by norm_num) h))
    (midB_mono hr (neg_le_neg h))

theorem midRowPrice_zero (hr : 9 ≤ r) : midRowPrice r 0 = 1 := by
  simp [midRowPrice, midB_zero hr (by norm_num : (0:ℝ) ≤ 0.21)]

/-- The positive and negative premiums have disjoint active sides. -/
theorem midRowPrice_slope_le (hr : 9 ≤ r) (huv : u ≤ v) :
    midRowPrice r v - midRowPrice r u ≤ 1.377 * (v-u) := by
  have hn (x : ℝ) (hx : x ≤ 0) := midB_zero hr (hx.trans (by norm_num))
  unfold midRowPrice
  rcases le_total 0 u with hu | hu
  · rw [hn _ (neg_nonpos.mpr hu), hn _ (neg_nonpos.mpr (hu.trans huv))]
    linarith only [positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.377) huv]
  rw [show positivePrice 1.377 u = 0 by simp [positivePrice, hu]]
  rcases le_total v 0 with hv | hv
  · rw [show positivePrice 1.377 v = 0 by simp [positivePrice, hv]]
    linarith only [midB_slope_le hr (neg_le_neg huv)]
  rw [hn _ (neg_nonpos.mpr hv)]
  have h₁ := positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.377) hv
  have h₂ := midB_slope_le hr (neg_nonneg.mpr hu)
  rw [positivePrice_zero] at h₁
  rw [hn _ le_rfl] at h₂
  linarith only [h₁, h₂]

theorem midRowPrice_lower (hr : 9 ≤ r) (hT : 0 ≤ T) :
    midRowPrice r u - 1.377*T ≤ midRowPrice r (u-T) := by
  linarith only [midRowPrice_slope_le hr (sub_le_self u hT)]

theorem abs_midRowPrice_le (hr : 9 ≤ r) (u : ℝ) :
    |midRowPrice r u| ≤ 1 + 3*|u| := by
  have hzero := midRowPrice_zero hr
  rw [abs_le]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    constructor <;> linarith only [h, hzero, midRowPrice_mono hr h, midRowPrice_slope_le hr h]
  rw [abs_of_nonneg h]
  constructor <;> linarith only [h, hzero, midRowPrice_mono hr h, midRowPrice_slope_le hr h]

theorem mid_original_price_le (hr : 9 ≤ r) (hT : 0 ≤ T) (U : ℝ) :
    midRowPrice r (U-T) ≤ 1+U+positivePrice 1.377 U-T := by
  unfold midRowPrice
  have hp := positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.377) (sub_le_self U hT)
  linarith only [hp, midB_nonneg hr (-(U-T))]

theorem midB_log_le (hr : 9 ≤ r) (hf : 0 < f) :
    f * midB r (Real.log f) ≤ 0.377 * cutPsi 1.377 f := by
  rcases le_total f 1 with h | h
  · rw [midB_zero hr ((Real.log_nonpos hf.le h).trans (by norm_num)), mul_zero]
    exact mul_nonneg (by norm_num) (cutPsi_nonneg (by norm_num) hf.le)
  rw [cutPsi_right (by norm_num) h, psi]
  have he := midB_exp_bound hr (Real.log f)
  rw [Real.exp_neg, Real.exp_log hf] at he
  linarith only [mul_le_mul_of_nonneg_left he hf.le, mul_inv_cancel₀ hf.ne']

theorem mid_first_price_ge (hr : 9 ≤ r) (hf : 0 < f) (hT : 0 ≤ T) :
    1-f*midRowPrice r (-Real.log f-T) ≤ 1.377*(cutPsi 1.377 f + f*T) := by
  have hd := midRowPrice_lower (u := -Real.log f) hr hT
  have hb := midB_log_le hr hf
  unfold midRowPrice at hd ⊢
  rw [neg_neg] at hd
  unfold cutPsi psi at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hd hf.le]

end JointEntropy
