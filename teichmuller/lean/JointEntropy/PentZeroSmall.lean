import JointEntropy.PentZeroTails

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem near (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : L ∈ Icc (0.7:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) (hs : v ≤ 0.001) :
    remainder p t v (2*√(1/L)) 0 ≤ L+0.7*v := by
  have h₀ : 0 < L := by linarith only [hL.1]
  have ha := (angle_bounds hp ⟨hv.1,hv.2.trans ht.2⟩).1
  have hm := margin_eq (p := p) (v := v) h₀ (show 0 < t+0 by simpa using ht.1) le_rfl
  rw [root_id ⟨h₀,hL.2⟩,deficit,add_zero,add_zero,add_zero,one_div,log_inv] at hm
  linarith only [hm,base_lower hL ht,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
    mul_nonpos_of_nonneg_of_nonpos hv.1 (log_nonpos ht.1.le ht.2),sq_nonneg (1-t-150*v),
    mul_le_mul_of_nonneg_left hs hv.1,hv.1]

theorem near_log (hL : 0.73 ≤ L) (ht : t ≤ 0.08) (hu : u ∈ Icc t L)
    (hv : v ∈ Icc (0:ℝ) 0.001) (ht₀ : 0 < t) : 0.7*v ≤ u-t+v*logPrice L u := by
  have hu₀ := ht₀.trans_le hu.1
  unfold logPrice
  rcases le_total u 0.1 with h|h
  · have he := log_le_log (by norm_num : (0:ℝ) < 2^2) (show 2^2 ≤ L/u from (le_div_iff₀ hu₀).mpr (by linarith))
    rw [log_pow] at he;push_cast at he
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left
      (by linarith only [he,Real.log_two_gt_d9] : 0.7 ≤ 0.6*log (L/u)) hv.1).trans
        (le_add_of_nonneg_left (sub_nonneg.mpr hu.1)))
  linarith only [h,ht,hv.2,mul_nonneg hv.1 (log_nonneg ((one_le_div hu₀).mpr hu.2))]

theorem root_ge_log (hL : L ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) L) :
    logPrice L u ≤ rootPrice L u := by
  have hh := hL.1
  have h₀ := hu.1
  have hr := log_le_sub_one_of_pos (show 0 < √(L/u) by positivity)
  rw [log_sqrt (by positivity)] at hr
  have hm := mul_nonneg (sub_nonneg.mpr (one_le_sqrt.mpr ((one_le_div hh).mpr hL.2)))
    (sub_nonneg.mpr (one_le_sqrt.mpr ((one_le_div h₀).mpr hu.2)))
  rw [sub_mul,mul_sub,← sqrt_mul (by positivity),show 1/L*(L/u) = 1/u by field_simp] at hm
  unfold logPrice rootPrice;linarith only [hr,hm]

end JointEntropy.Grid.PentProjection.Zero
