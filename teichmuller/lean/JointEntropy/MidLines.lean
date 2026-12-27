import JointEntropy.MidPrice
import JointEntropy.MidNodeDefs
import JointEntropy.MidRange

/-! The range variable r is n-2, not the dimension of a merged row. -/
open Real Set Teichmuller
namespace JointEntropy

theorem mid_long_line {p v r : ℝ} (hr : 9 ≤ r)
    (hp : p ∈ Ioc (1:ℝ) 6.07) (hv : v ∈ Icc (1/2:ℝ) 1) :
    heightFactor p v ≤ midTime v + midB r (midTime v) := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have hw := H_concave.2 (show (1/2 : ℝ) ∈ Ici 0 by norm_num)
    (mem_Ici.mpr zero_le_one) (show 0 ≤ 2*(1-v) by linarith only [hv.2])
    (show 0 ≤ 2*v-1 by linarith only [hv.1]) (by ring)
  simp only [smul_eq_mul, H_one, mul_zero, add_zero, mul_one,
    show 2*(1-v)*(1/2)+(2*v-1)=v by ring] at hw
  unfold H Real.negMulLog at hw
  rw [one_div, log_inv] at hw
  have hp0 : 0 < p := by linarith only [hp.1]
  have hγ : 1-1/p ≤ log 2 + 0.173 := by
    have h := one_div_le_one_div_of_le hp0 hp.2
    linarith only [h, log_two_gt_d9]
  have hγ' : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith only [hp.1]))
  refine le_trans ?_ (le_add_of_nonneg_right (midB_nonneg hr _))
  have h₁ := sub_nonneg.mpr hv.2
  unfold heightFactor midTime
  refine (mul_le_of_le_one_right (div_nonneg (mul_nonneg hγ' h₁) hv0.le)
    (sub_le_self _ (rpow_nonneg h₁ p))).trans ?_
  rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hv0]
  norm_num at hw
  linarith only [hw, mul_le_mul_of_nonneg_right hγ h₁]

end JointEntropy

