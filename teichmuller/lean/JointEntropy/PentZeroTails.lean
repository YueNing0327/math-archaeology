import JointEntropy.PentTailFinish

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem small (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : L ∈ Ioc (0:ℝ) 0.01)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) :
    remainder p t v (2*√(1/L)) 0 ≤ L := by
  have h₁ := hL.1
  have ht₁ := ht.1
  have hh : 10 ≤ √(1/L) := le_sqrt_of_sq_le ((le_div_iff₀ h₁).mpr (by linarith only [hL.2]))
  have hl := log_le_sub_one_of_pos (show 0 < √(1/L)/10 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity),one_div,log_inv] at hl
  have hlog := log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [log_pow] at hlog;push_cast at hlog
  rw [← one_div] at hl
  have hD : 11-2*√(1/L) ≤ log L := by linarith only [hlog,Real.log_two_lt_d9,hl,hh]
  have ha := (angle_bounds hp ⟨hv.1,hv.2.trans ht.2⟩).1
  have hb := log_le_sub_one_of_pos (div_pos h₁ ht₁)
  rw [log_div h₁.ne' ht₁.ne'] at hb
  have hc := mul_le_mul_of_nonneg_right hb ht₁.le
  simp only [sub_mul,div_mul_cancel₀ _ ht₁.ne'] at hc
  simp only [remainder,add_zero,log_one,mul_zero]
  linarith only [hc,mul_le_mul_of_nonneg_right hD ht₁.le,mul_le_mul_of_nonneg_left
    (ha.trans (mul_le_mul_of_nonneg_left hv.2 (by norm_num))) (sub_nonneg.mpr ht.2),sq_nonneg t,
    mul_nonpos_of_nonneg_of_nonpos hv.1 (log_nonpos ht₁.le ht.2)]

theorem base_lower (hL : L ∈ Icc (0.7:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    0.03*(1-t)^2 ≤ Qbase L t := by
  have h₀ : 0 < L := by linarith only [hL.1]
  have ht₀ := ht.1
  have h₁ : (L-t)^2/4 ≤ L-t+t*log (t/L) := by
    have hu := sqrt_pos.mpr h₀
    have hv := sqrt_pos.mpr ht₀
    have ha := log_le_sub_one_of_pos (div_pos hu hv)
    rw [log_div hu.ne' hv.ne',log_sqrt h₀.le,log_sqrt ht₀.le] at ha
    have hh := mul_le_mul_of_nonneg_left ha ht₀.le
    simp only [mul_sub,show t*(√L/√t) = √t*√L by field_simp; rw [sq_sqrt ht₀.le]] at hh
    rw [log_div ht₀.ne' h₀.ne']
    have hl : (L-t)^2 ≤ 4*(√L-√t)^2 := by
      have he : L-t = (√L-√t)*(√L+√t) := by nlinarith only [sq_sqrt h₀.le,sq_sqrt ht₀.le]
      rw [he,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sqrt_le_one.mpr hL.2,sqrt_le_one.mpr ht.2,hu,hv]) (sq_nonneg _)
    nlinarith only [hh,hl,sq_sqrt h₀.le,sq_sqrt ht₀.le]
  have h₂ : (1-L)^2/8 ≤ lift 1 L := by
    let r := √(1/L)
    have hr : 1 ≤ r := one_le_sqrt.mpr ((one_le_div h₀).mpr hL.2)
    have hr₀ := zero_lt_one.trans_le hr
    have he : (1/r)^2 = L := by unfold r; rw [div_pow,sq_sqrt (by positivity)];field_simp

    rw [lift,max_eq_right hr,ξ]
    have h₄ := Real.log_le_sub_one_of_pos (show 0 < √r by positivity)
    rw [log_sqrt hr₀.le] at h₄
    have h₅ := sq_sqrt hr₀.le
    have h₆ : (1-L)/4 ≤ √r-1 := by
      have ht := log_le_sub_one_of_pos h₀
      rw [←he,log_pow,one_div,log_inv] at ht
      rw [one_div] at he
      push_cast at ht; linarith only [ht,h₄,he]
    linarith only [h₄,h₅,mul_nonneg (sub_nonneg.mpr h₆) (by linarith only [h₆,hL.2] : 0 ≤ √r-1+(1-L)/4)]
  unfold Qbase
  rcases le_total t 0.3 with h|h
  · linarith only [h₁,mul_nonneg ht₀.le (lift_nn L),sq_nonneg (L-t-0.4),hL.1,h,
      mul_nonneg ht₀.le (sub_nonneg.mpr ht.2),ht₀]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ ht₀.le,mul_le_mul_of_nonneg_right h (sq_nonneg (1-L)),
    sq_nonneg (L-t-(1-L)/6)]

end JointEntropy.Grid.PentProjection.Zero
