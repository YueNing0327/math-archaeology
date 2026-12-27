import JointEntropy.HexPrice

/-! The high initial slope in six-small-slope §2 starts strictly after
the plateau. On the two exponential pieces the tilted slope increases;
after the upper cutoff the actual slope is constant. -/
open Set
namespace JointEntropy.Hex

variable {t u w Δ : ℝ}

theorem offset_drop (hΔ : 0 ≤ Δ) :
    offset w - offset (w+Δ) ≤ 0.52*Δ := by
  have h := le_add_of_nonneg_right (a := w) hΔ
  unfold offset
  linarith only [positiveSlope_mono 2.0472 h, slope_upper (neg_le_neg h)]

private theorem envelope_eq (ht : sixT₁ ≤ t) : sixNegativeSlope t = sixEnvelopeSlope t := by
  have ha := sixT₁_bounds.1.trans_le ht
  have h1 := sixA_bounds.1.trans ha
  rw [sixNegativeSlope, ite_eq_right (zero_lt_one.trans h1).not_ge, ite_eq_right h1.not_ge,
    ite_eq_right ha.not_ge]
  rcases ht.eq_or_lt with he | he
  · rw [← he, ite_eq_left le_rfl, sixEnvelopeSlope_join]
  rw [ite_eq_right he.not_ge]

private theorem slope_left (ht : sixT₁ ≤ t) (hu : t ≤ 4*Real.log 2) :
    sixNegativeSlope t = Real.exp (t/4)-1 :=
  (envelope_eq ht).trans (sixEnvelopeSlope_first
    ⟨((zero_lt_one.trans sixA_bounds.1).trans sixT₁_bounds.1).le.trans ht,hu⟩)

private theorem slope_right (ht : 4*Real.log 2 ≤ t) (hu : t ≤ sixTransition) :
    sixNegativeSlope t = Real.exp ((t+Real.log 2)/5)-1 := by
  have hlo : Real.log 2 ≤ (t+Real.log 2)/5 := by linarith only [ht]
  have hhi : (t+Real.log 2)/5 ≤ Real.log (1+1.04715) := by
    unfold sixTransition at hu; linarith only [hu]
  rw [envelope_eq (sixT₁_bounds.2.le.trans ht), sixEnvelopeSlope,
    min_eq_right (by linarith only [ht] : (t+Real.log 2)/5 ≤ t/4),
    max_eq_right (by linarith only [(Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp hlo]),
    min_eq_right (by linarith only [(Real.le_log_iff_exp_le
      (by norm_num : (0:ℝ)<1+1.04715)).mp hhi])]

private theorem slope_end : sixNegativeSlope sixTransition = 1.04715 := by
  rw [slope_right sixTransition_lower.le le_rfl, sixTransition,
    show (5*Real.log (1+1.04715) - Real.log 2 + Real.log 2)/5 =
      Real.log (1+1.04715) by ring, Real.exp_log (by norm_num)]
  norm_num

private theorem tilted_left (ht : sixT₁ ≤ t) (h : t ≤ u) (hu : u ≤ 4*Real.log 2) :
    0.38*(u-t) ≤ sixNegativeSlope u - sixNegativeSlope t := by
  rw [slope_left (ht.trans h) hu, slope_left ht (h.trans hu)]
  have he : 1+0.535 ≤ Real.exp (t/4) := by
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    unfold sixT₁ at ht
    linarith only [ht]
  have hh := Real.add_one_le_exp (u/4-t/4)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h), h]

private theorem tilted_right (ht : 4*Real.log 2 ≤ t) (h : t ≤ u) (hu : u ≤ sixTransition) :
    0.38*(u-t) ≤ sixNegativeSlope u - sixNegativeSlope t := by
  rw [slope_right (ht.trans h) hu, slope_right ht (h.trans hu)]
  have he : 2 ≤ Real.exp ((t+Real.log 2)/5) :=
    (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith only [ht])
  have hh := Real.add_one_le_exp ((u+Real.log 2)/5-(t+Real.log 2)/5)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h), h]

private theorem tilted (ht : sixT₁ ≤ t) (h : t ≤ u) (hu : u ≤ sixTransition) :
    0.38*(u-t) ≤ sixNegativeSlope u - sixNegativeSlope t := by
  rcases le_total (4*Real.log 2) t with ht' | ht'
  · exact tilted_right ht' h hu
  rcases le_total u (4*Real.log 2) with hu' | hu'
  · exact tilted_left ht h hu'
  linarith only [tilted_left ht ht' le_rfl, tilted_right le_rfl hu' hu]

private theorem at_first : sixNegativeSlope sixT₁ = 0.535 :=
  (envelope_eq le_rfl).trans sixEnvelopeSlope_join

/-- The cubic lies above its tangent at 0.65. The exact remainder is
(0.35 − 0.06(t+1.30))(t−0.65)². -/
private theorem lower_before (ht : t ≤ sixT₁) :
    -0.117 ≤ sixNegativeSlope t - 0.38*t := by
  have hk : sixT₁ ≤ 1.7142 := by unfold sixT₁; linarith only [six_log_bounds.2]
  rw [sixNegativeSlope]
  split
  · rename_i h; linarith only [h]
  split
  · rename_i h
    have he : 0 ≤ 0.35-0.06*(t+1.30) := by linarith only [h]
    linarith only [h, mul_nonneg he (sq_nonneg (t-0.65))]
  rename_i h
  split
  · have h1 := (not_le.mp h).le
    linarith only [h1, mul_le_mul_of_nonneg_right sixK_bounds.1.le (sub_nonneg.mpr h1)]
  linarith only [ht, hk]

private theorem lower_tilt (ht : t ≤ sixTransition) :
    -0.117 ≤ sixNegativeSlope t - 0.38*t := by
  rcases le_total t sixT₁ with h | h
  · exact lower_before h
  linarith only [lower_before (le_refl sixT₁), tilted le_rfl h ht]

private theorem transition_bound : 1.04715 - 0.38*sixTransition ≤ -0.05 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/(1+1.04715))
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  unfold sixTransition
  norm_num at h ⊢
  linarith only [h, Real.log_two_gt_d9]

private theorem upper_tilt (ht : sixT₁ ≤ t) :
    sixNegativeSlope t - 0.38*t ≤ -0.05 := by
  rcases le_total t sixTransition with h | h
  · linarith only [tilted ht h le_rfl, slope_end, transition_bound]
  linarith only [(sixNegativeSlope_mem t).2, h, transition_bound]

theorem high_slope (hΔ : 0 ≤ Δ) (hw : 0.535 < offset w) :
    offset w - offset (w+Δ) ≤ 0.38*Δ + 0.067 := by
  have h := le_add_of_nonneg_right (a := w) hΔ
  have hp := positiveSlope_mono 2.0472 h
  unfold offset at hw ⊢
  rcases le_total 0 w with hw0 | hw0
  · rw [negative_flat (neg_nonpos.mpr hw0)]
    linarith only [hp, (sixNegativeSlope_mem (-(w+Δ))).1, hΔ]
  have ht : sixT₁ ≤ -w := by
    rw [positive_flat hw0, zero_add] at hw
    exact le_of_not_gt fun h' => hw.not_ge ((slope_mono h'.le).trans_eq at_first)
  rcases le_total (-(w+Δ)) sixTransition with he | he
  · linarith only [hp, lower_tilt he, upper_tilt ht]
  linarith only [hp, (sixNegativeSlope_mem (-w)).2, slope_mono he, slope_end, hΔ]

end JointEntropy.Hex
