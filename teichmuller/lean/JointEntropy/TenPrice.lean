import JointEntropy.TenRate
import JointEntropy.TenDual
import JointEntropy.TenBudget
import JointEntropy.CutPsi

/-! The row price for the ten-dimensional branch. Both side premiums
share a single 0.431 slope budget, since their active domains are disjoint. -/

noncomputable section
namespace JointEntropy.Ten
open Set

variable {q t : ℝ}

private theorem delay (hq : admissible q) : 0.58 ≤ T q :=
  (by norm_num : (0.58:ℝ) ≤ 0.599).trans (T_bounds hq).1

private theorem rate_floor (hq : admissible q) (ht : t ≤ 0.58) : rate q t = 0 := by
  have h := sub_nonpos.mpr (ht.trans (delay hq))
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  simp [rate, max_eq_right h, min_eq_right hq0]

theorem B_zero (hq : admissible q) (ht : t ≤ 0.58) : B q t = 0 := by
  rw [B, rate_floor hq ht]
  simp [E]

theorem B_continuous (hq : admissible q) : Continuous (B q) :=
  continuous_iff_continuousAt.mpr fun x => (B_deriv hq x).continuousAt

theorem price_deriv (hq : admissible q) (t : ℝ) :
    HasDerivAt (price q) (1 + positiveSlope 1.431 t + rate q (-t)) t := by
  have h := hasDerivAt_id' t
  have hp := positivePrice_hasDerivAt (by norm_num : (1:ℝ) ≤ 1.431) t
  have hn := (B_deriv hq (-t)).comp t h.neg
  convert ((h.const_add 1).add hp).sub hn using 1
  · rfl
  · ring

theorem price_extra (hq : admissible q) (t : ℝ) :
    positiveSlope 1.431 t + rate q (-t) ∈ Icc (0:ℝ) 0.431 := by
  have hp := positiveSlope_mem (by norm_num : (1:ℝ) ≤ 1.431) t
  have hn := rate_mem hq (-t)
  refine ⟨add_nonneg hp.1 hn.1, ?_⟩
  rcases le_total t 0 with ht|ht
  · have h := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    rw [positiveSlope, max_eq_right h, min_eq_right (by norm_num), zero_add]
    exact hn.2.trans hq.2
  · rw [rate_floor hq ((neg_nonpos.mpr ht).trans (by norm_num)), add_zero]
    linarith only [hp.2]

variable {r u v T f : ℝ}

theorem price_continuous (hr : admissible r) : Continuous (price r) := by
  have hp := positivePrice_continuous (by norm_num : (1 : ℝ) ≤ 1.431)
  exact ((continuous_const.add continuous_id').add hp).sub
    ((B_continuous hr).comp continuous_id'.neg)

theorem price_mono (hr : admissible r) : Monotone (price r) := by
  intro u v h
  exact sub_le_sub (add_le_add (add_le_add_right h 1) (positivePrice_mono (by norm_num) h))
    (B_mono hr (neg_le_neg h))

theorem price_zero (hr : admissible r) : price r 0 = 1 := by
  simp [price, B_zero hr (by norm_num : (0:ℝ) ≤ 0.58)]

/-- The positive and negative premiums have disjoint active sides. -/
theorem price_slope_le (hr : admissible r) (huv : u ≤ v) :
    price r v - price r u ≤ 1.431 * (v-u) := by
  have hn (x : ℝ) (hx : x ≤ 0) := B_zero hr (hx.trans (by norm_num))
  unfold price
  rcases le_total 0 u with hu | hu
  · rw [hn _ (neg_nonpos.mpr hu), hn _ (neg_nonpos.mpr (hu.trans huv))]
    linarith only [positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.431) huv]
  rw [show positivePrice 1.431 u = 0 by simp [positivePrice, hu]]
  rcases le_total v 0 with hv | hv
  · rw [show positivePrice 1.431 v = 0 by simp [positivePrice, hv]]
    linarith only [B_slope hr (neg_le_neg huv)]
  rw [hn _ (neg_nonpos.mpr hv)]
  have h₁ := positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.431) hv
  have h₂ := B_slope hr (neg_nonneg.mpr hu)
  rw [positivePrice_zero] at h₁
  rw [hn _ le_rfl] at h₂
  linarith only [h₁, h₂]

theorem price_lower (hr : admissible r) (hT : 0 ≤ T) :
    price r u - 1.431*T ≤ price r (u-T) := by
  linarith only [price_slope_le hr (sub_le_self u hT)]

theorem abs_price_le (hr : admissible r) (u : ℝ) :
    |price r u| ≤ 1 + 3*|u| := by
  have hzero := price_zero hr
  rw [abs_le]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    constructor <;> linarith only [h, hzero, price_mono hr h, price_slope_le hr h]
  rw [abs_of_nonneg h]
  constructor <;> linarith only [h, hzero, price_mono hr h, price_slope_le hr h]

theorem mid_original_price_le (hr : admissible r) (hT : 0 ≤ T) (U : ℝ) :
    price r (U-T) ≤ 1+U+positivePrice 1.431 U-T := by
  unfold price
  have hp := positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.431) (sub_le_self U hT)
  linarith only [hp, B_nonneg hr (-(U-T))]

theorem B_log_le (hr : admissible r) (hf : 0 < f) :
    f * B r (Real.log f) ≤ 0.431 * cutPsi 1.431 f := by
  rcases le_total f 1 with h | h
  · rw [B_zero hr ((Real.log_nonpos hf.le h).trans (by norm_num)), mul_zero]
    exact mul_nonneg (by norm_num) (cutPsi_nonneg (by norm_num) hf.le)
  rw [cutPsi_right (by norm_num) h, psi]
  have he := B_exp hr (delay hr) (Real.log f)
  rw [Real.exp_neg, Real.exp_log hf] at he
  linarith only [mul_le_mul_of_nonneg_left he hf.le, mul_inv_cancel₀ hf.ne']

theorem mid_first_price_ge (hr : admissible r) (hf : 0 < f) (hT : 0 ≤ T) :
    1-f*price r (-Real.log f-T) ≤ 1.431*(cutPsi 1.431 f + f*T) := by
  have hd := price_lower (u := -Real.log f) hr hT
  have hb := B_log_le hr hf
  unfold price at hd ⊢
  rw [neg_neg] at hd
  unfold cutPsi psi at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hd hf.le]

end JointEntropy.Ten
end
