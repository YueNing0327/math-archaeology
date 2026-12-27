import JointEntropy.TenTariff

/-! Growth of the ten-dimensional capped entropy slope. In the residual
variable 1 − 1.58 * rate the free branch is exponential and the cap is
a lower bound. This comparison also covers intervals that cross both
switches. -/
namespace JointEntropy.Ten

variable {q x y : ℝ}

private theorem residual (q t : ℝ) :
    1-1.58*rate q t =
      max (1-1.58*q) (Real.exp (-(1.58/3.125)*max (t-T q) 0)) := by
  rw [rate, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.58), ← max_sub_sub_left,
    mul_div_cancel₀ _ (by norm_num : (1.58:ℝ) ≠ 0), sub_sub_cancel]

private theorem residual_growth (hq : admissible q) (h : x ≤ y) :
    (1-1.58*rate q x)*Real.exp (-((1.58/3.125)*(y-x))) ≤ 1-1.58*rate q y := by
  rw [residual, residual, max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  refine max_le ((mul_le_of_le_one_right ?_ ?_).trans (le_max_left _ _)) ?_
  · linarith only [hq.2]
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by norm_num) (sub_nonneg.mpr h)))
  · refine le_trans ?_ (le_max_right _ _)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm : max (y-T q) 0 ≤ max (x-T q) 0 + (y-x) := by
      exact max_le (by linarith only [le_max_left (x-T q) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr h))
    linarith only [hm]

theorem rate_model (hq : admissible q) (h : x ≤ y) :
    rate q x ≥ (1-(1-1.58*rate q y)*Real.exp ((1.58/3.125)*(y-x)))/1.58 := by
  have he := residual_growth hq h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at he
  rw [ge_iff_le, div_le_iff₀ (by norm_num)]
  linarith only [he]

theorem rate_growth (hq : admissible q) (h : x ≤ y) :
    rate q y-rate q x ≤ Q (rate q x)*(y-x) := by
  have hn : 0 ≤ 1-1.58*rate q x := by
    rw [residual]
    exact (Real.exp_pos _).le.trans (le_max_right _ _)
  have he := (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-((1.58/3.125)*(y-x)))) hn).trans (residual_growth hq h)
  rw [Q, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith only [he]

theorem rate_large (hq : admissible q) (hT : T q ≤ 0.600) {t : ℝ} (ht : 1 ≤ t) :
    0.1 ≤ rate q t := by
  rw [rate]
  refine le_min (by linarith only [hq.1]) ?_
  have he : Real.exp (-(1.58/3.125)*max (t-T q) 0) ≤ 0.84 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp ((1.58/3.125)*max (t-T q) 0),
      le_max_left (t-T q) 0, hT, ht]
  rw [le_div_iff₀ (by norm_num)]
  linarith only [he]

end JointEntropy.Ten
