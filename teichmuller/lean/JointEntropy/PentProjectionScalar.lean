import JointEntropy.PentTriangle

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


/-! A coarser internal entropy tariff avoids numerical certificates:
0.118 * 3.389 < 0.4 and 0.118 * 8.411 < 1. -/
def cap (v : ℝ) := min 0.894 (8.411*v)

theorem cap_bound (hp : p ∈ Ioc (1:ℝ) 9.411) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ω p v ≤ cap v := by
  have hp0 := zero_lt_one.trans hp.1
  have hg := sub_nonneg.mpr ((div_le_one hp0).mpr hp.1.le)
  unfold ω cap
  refine le_min ((mul_le_of_le_one_right hg (sub_le_self _
    (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _))).trans ?_) ?_
  · linarith only [one_div_le_one_div_of_le hp0 hp.2]
  have he := one_add_mul_self_le_rpow_one_add (neg_le_neg hv.2) hp.1.le
  rw [← sub_eq_add_neg] at he
  refine (mul_le_mul_of_nonneg_left (show 1-(1-v)^p ≤ p*v by linarith only [he]) hg).trans ?_
  rw [← mul_assoc,sub_mul,one_mul,one_div_mul_cancel hp0.ne']
  exact mul_le_mul_of_nonneg_right (by linarith only [hp.2]) hv.1

private theorem log_bound : 2.22 ≤ Real.log (1/0.107) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2^3*0.107)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  rw [one_div,Real.log_inv]
  norm_num at h
  linarith only [h,Real.log_two_gt_d9]

theorem entropy {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    (1-v)*cap v ≤ 3.389*v*Real.log (1/v) := by
  have hv0 := hv.1
  have h₀ := sub_nonneg.mpr hv.2
  rcases le_total v 0.107 with h|h
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h₀).trans ?_
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < v/0.107)
    rw [Real.log_div hv0.ne' (by norm_num)] at hh
    have hl := log_bound
    rw [one_div,Real.log_inv] at hl ⊢
    norm_num at hh
    ring_nf at hh
    rw [mul_comm (8.411:ℝ),mul_left_comm, mul_comm (3.389:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,hl,h]) hv0.le
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) h₀).trans ?_
    let b := ((1/v)-1) / ((1/0.107:ℝ)-1)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ((one_le_div hv0).mpr hv.2)) (by norm_num)
    have hb1 : b ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 1/0.107-1)).mpr
      (sub_le_sub (one_div_le_one_div_of_le (by norm_num) h) le_rfl)
    have he := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (show (0:ℝ) < 1/0.107 by norm_num))
      (mem_Ioi.mpr zero_lt_one) hb (sub_nonneg.mpr hb1) (add_sub_cancel _ _)
    simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at he
    rw [show b*(1/0.107)+(1-b) = 1/v by unfold b; ring] at he
    have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left log_bound hb).trans he) hv0.le
    have hmul : v*(b*2.22) = (1-v)*2.22 / ((1/0.107:ℝ)-1) := by
      unfold b
      field_simp
    rw [hmul] at hm
    rw [one_div v,Real.log_inv] at hm ⊢
    ring_nf at hm
    linarith only [hm,h₀]

end JointEntropy.Grid.PentProjection
