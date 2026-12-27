import JointEntropy.HexReserveDefs
import JointEntropy.MidFirstSlope

/-! The end intervals in six-normal.md §5. Both hold even without a
rebate, with the larger displacement 1/6 in place of 0.157. -/
open Set
namespace JointEntropy.Hex

variable {β ξ : ℝ}

/-- At small widths the supporting line of log at 1/16 suffices. -/
theorem reserve_narrow (hβ : β ∈ Ioc (0:ℝ) 0.05)
    (hξ : ξ ∈ Icc (0:ℝ) (Real.log 2)) :
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) ≤ β-1-Real.log β := by
  have hlog := Real.log_le_sub_one_of_pos (mul_pos
    (show (0:ℝ) < 2^4 by norm_num) hβ.1)
  rw [Real.log_mul (by norm_num) hβ.1.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  refine (mul_le_mul_of_nonneg_left (sixNegativeSlope_mem _).2
    (add_nonneg zero_le_one hξ.1)).trans ?_
  linarith only [hlog, hβ.2, hξ.2, Real.log_two_gt_d9]

/-- Near full width T ≤ (25/21)(1-β) is in the initial polynomial
piece. This estimate also includes β=1 and ξ=0. -/
theorem reserve_wide (hβ : β ∈ Icc (0.98:ℝ) 1)
    (hξ : ξ ∈ Icc (0:ℝ) ((1/6)*(1-β)/β)) :
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) ≤ β-1-Real.log β := by
  let s := 1-β
  let T := -Real.log β+ξ
  have hb : 0 < β := lt_of_lt_of_le (by norm_num) hβ.1
  have hs : 0 ≤ s := sub_nonneg.mpr hβ.2
  have hs' : s ≤ 0.02 := by unfold s; linarith only [hβ.1]
  have hu : s/β ≤ (50/49)*s := by
    rw [div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hβ.1 hs]
  have hxi : ξ ≤ (25/147)*s := by
    have h : ξ ≤ (1/6)*(s/β) := hξ.2.trans_eq (by unfold s; ring)
    linarith only [h, hu]
  have ht : T ≤ (25/21)*s := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hlog
    have h : -Real.log β ≤ s/β := by
      unfold s
      rw [sub_div, div_self hb.ne', one_div]
      exact hlog
    unfold T
    linarith only [h,hu,hxi]
  have ht0 : 0 ≤ T := add_nonneg (neg_nonneg.mpr (Real.log_nonpos hb.le hβ.2)) hξ.1
  have ht1 : T ≤ 1 := by linarith only [ht,hs']
  have hm : sixNegativeSlope T ≤ 0.35*T^2 := by
    rw [sixNegativeSlope, ite_eq_left ht1]
    split
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    exact sub_le_self _ (mul_nonneg (by norm_num) (pow_nonneg ht0 _))
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (by norm_num))
  have hx : 1+ξ ≤ 1+1/294 := by linarith only [hxi, hs']
  refine (mul_le_mul hx hm' (sixNegativeSlope_mem T).1 (by norm_num)).trans ?_
  refine le_trans (b := s^2/2) (by linarith only [sq_nonneg s]) ?_
  apply le_of_mul_le_mul_left _ (add_pos zero_lt_one hb)
  unfold s
  linarith only [mid_log_lower (β := β) ⟨hb,hβ.2⟩, pow_nonneg (sub_nonneg.mpr hβ.2) 3]

end JointEntropy.Hex
