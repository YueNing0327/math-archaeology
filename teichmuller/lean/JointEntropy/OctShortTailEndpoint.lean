import JointEntropy.OctBudgetDefs

/-! The left tail in eight-small §4. A single tangent to log at 1024
controls the entire interval, including the limit at zero. -/
open Set
namespace JointEntropy.Oct

private theorem tail_log {Z : ℝ} (hZ : Z ∈ Ioc (0:ℝ) (1/64)) :
    Z * Real.log (28/Z) ≤ 1/8 := by
  have h0 := hZ.1
  have hb : Real.log 1024 ≤ 7 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have ht := Real.log_le_sub_one_of_pos (show 0 < 28/Z/1024 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  have hmul := mul_le_mul_of_nonneg_left ht h0.le
  rw [mul_sub, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ h0.ne'] at hmul
  linarith only [hmul, mul_le_mul_of_nonneg_left hb h0.le, hZ.2]

private theorem tail_knee {h x : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (1/9:ℝ) (1/2)) :
    0.006*h + h*0.27*min (1/x) A₀ + extraKnee h x ≤ 3.1 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have h1x : 0 ≤ 1-x := by linarith [hx.2]
  have hlog : Real.log (1-x)+2*Real.log 2*x ≤ 0.4*x := by
    linarith only [Real.log_le_sub_one_of_pos (by linarith only [hx.2] : 0 < 1-x),
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hx0.le, hx0]
  have hmul : 1.613*h*(1-x) ≤ 1.613 := by
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) hh.1)
      (sub_le_self _ hx0.le)).trans (mul_le_of_le_one_right (by norm_num) hh.2)
  have hk : extraKnee h x ≤ 0.65 := by
    rw [extraKnee, div_le_iff₀ hx0]
    have hf : 0 ≤ 1.613*h*(1-x) := mul_nonneg (mul_nonneg (by norm_num) hh.1) h1x
    linarith only [mul_le_mul_of_nonneg_left hlog hf,
      mul_le_mul_of_nonneg_right hmul hx0.le, hx0]
  have hx' : 1/x ≤ 9 := (div_le_iff₀ hx0).mpr (by linarith [hx.1])
  have hmin : min (1/x) A₀ ≤ 9 := (min_le_left _ _).trans hx'
  linarith only [hk, mul_le_mul_of_nonneg_left hmin hh.1, hh.2]

theorem tail_endpoint {p z b x : ℝ} (hZ : z^p ∈ Ioc (0:ℝ) (1/64))
    (hh : 0 ≤ H₁ p z) (ha : z^p/14 < 1-H₁ p z) (hs : 5.39 < S p z*z^p)
    (hj : J p z < 2.32) (hd : 0 ≤ D p z) (hb : b ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ Icc (1/9:ℝ) (1/2)) : Endpoint p z b x := by
  let Z := z^p
  let h := H₁ p z
  have h0 : 0 < Z := hZ.1
  have ha0 : 0 < 1-h := (by positivity : 0 < Z/14).trans ha
  have hh1 : h ∈ Icc (0:ℝ) 1 := ⟨hh, by linarith only [ha0]⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hm : 0 < 1-h+h*x := add_pos_of_pos_of_nonneg ha0 (mul_nonneg hh hx0.le)
  have hm1 : 1-h+h*x ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 hh, hh]
  have hw : W h x ∈ Icc (0:ℝ) 15 := by
    rw [W]
    exact ⟨by positivity, (div_le_iff₀ hx0).mpr (by linarith only [hm1, hx.1])⟩
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : U h x ≤ 2 := by
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hm1).trans ?_
    exact (Real.exp_le_exp.mpr (show 2*Real.log 2*x ≤ Real.log 2 by
      linarith only [mul_le_mul_of_nonneg_left hx.2 hc.le])).trans_eq (Real.exp_log (by norm_num))
  have hden : 0 < 1-h+D p z*b := add_pos_of_pos_of_nonneg ha0 (mul_nonneg hd hb.1.le)
  have harg : U h x / (1-h+D p z*b) ≤ 28/Z := by
    rw [div_le_div_iff₀ hden h0]
    linarith only [mul_le_mul_of_nonneg_right hu h0.le, ha, mul_nonneg hd hb.1.le]
  have ht : 0 ≤ Real.log (28/Z) :=
    Real.log_nonneg ((one_le_div h0).mpr (by linarith only [hZ.2]))
  have hl := Real.log_le_log (div_pos (mul_pos hm (Real.exp_pos _)) hden) harg
  have hcap : 0 ≤ cap rho b := by
    unfold cap rho
    exact le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hbudget : 15 * Real.log (28/Z) ≤ claim p z x := by
    have hsmall : J p z + 0.006*h + h*0.27*min (1/x) A₀ + extraKnee h x ≤ 6 := by
      linarith only [hj, tail_knee hh1 hx]
    apply (mul_le_mul_iff_right₀ h0).mp
    unfold claim
    dsimp only [h, Z] at *
    linarith only [tail_log hZ, mul_le_mul_of_nonneg_left hsmall h0.le, hs, hZ.2]
  refine max_le ((mul_nonneg (by norm_num) ht).trans hbudget) ?_
  exact (sub_le_self _ (mul_nonneg ha0.le hcap)).trans
    ((mul_le_mul_of_nonneg_left hl hw.1).trans ((mul_le_mul_of_nonneg_right hw.2 ht).trans hbudget))

end JointEntropy.Oct
