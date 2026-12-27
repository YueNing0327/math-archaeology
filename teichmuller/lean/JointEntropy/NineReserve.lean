import JointEntropy.NineTariff
import JointEntropy.NineRate
import JointEntropy.MidFirstSlope

/-! nine-normal.md §5 (8). The linear tangent to the rate already
suffices. Use two supporting lines to -log below width one half, then
the Padé bound and a single positive cubic for larger widths. -/
open Set
namespace JointEntropy.Nine

variable {q β ξ : ℝ}

private theorem reserve_wide (hβ : β ∈ Ioc (0:ℝ) 1) :
    let w := (1-β)/3
    (1+w) * ((5/24)*(-Real.log β+w-0.24)) ≤ β-1-Real.log β := by
  intro w
  have hx := sub_nonneg.mpr hβ.2
  have hw : w ≤ 1/3 := by unfold w; linarith only [hβ.1]
  have hz := mul_le_mul_of_nonneg_left (mid_log_lower hβ)
    (show 0 ≤ 1 - (5/24)*(1+w) by linarith only [hw])
  have hpoly : (5/24)*(1+w)*(2*(1-β) + (1+β)*(w-0.24)) ≤ (1-β)^2 := by
    unfold w
    linarith only [sq_nonneg (1-β-1/3), sq_nonneg (1-β), hx, pow_nonneg hx 3]
  apply le_of_mul_le_mul_left _ (show 0 < 1+β by linarith only [hβ.1])
  linarith only [hpoly, hz]

private theorem reserve_affine (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β)))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ (5/24)*(-Real.log β+ξ-0.24)) :
    (1+ξ)*s ≤ β-1-Real.log β := by
  have hbound {w : ℝ} (hw : ξ ≤ w) :
      (1+ξ)*s ≤ (1+w)*((5/24)*(-Real.log β+w-0.24)) :=
    mul_le_mul (add_le_add le_rfl hw) (hs'.trans (by linarith only [hw])) hs
      (add_nonneg zero_le_one (hξ.1.trans hw))
  have hcap {w : ℝ} (hw : (1/6)*(1-β) ≤ w*β) : ξ ≤ w :=
    (hξ.2.trans (min_le_right _ _)).trans ((div_le_iff₀ hβ.1).mpr hw)
  have hquarter : 2.38 - 4*β ≤ -Real.log β := by
    have h := Real.log_le_sub_one_of_pos (mul_pos
      (show (0:ℝ) < 2^2 by norm_num) hβ.1)
    rw [Real.log_mul (by norm_num) hβ.1.ne', Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have hhalf : 1.69 - 2*β ≤ -Real.log β := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hβ.1)
    rw [Real.log_mul (by norm_num) hβ.1.ne'] at h
    linarith only [h, Real.log_two_gt_d9]
  rcases le_total β 0.225 with h₁ | h₁
  · have hw : ξ ≤ 0.7 := (hξ.2.trans (min_le_left _ _)).trans
      (by linarith only [Real.log_two_lt_d9])
    linarith only [hbound hw, hquarter, h₁]
  rcases le_total β 0.275 with h₂ | h₂
  · have hw : ξ ≤ 0.575 := hcap (by linarith only [h₁])
    linarith only [hbound hw, hquarter, h₂]
  rcases le_total β 0.325 with h₃ | h₃
  · have hw : ξ ≤ 0.44 := hcap (by linarith only [h₂])
    linarith only [hbound hw, hquarter, h₃]
  rcases le_total β 0.4 with h₄ | h₄
  · have hw : ξ ≤ 0.347 := hcap (by linarith only [h₃])
    linarith only [hbound hw, hhalf, h₄]
  rcases le_total β 0.5 with h₅ | h₅
  · have hw : ξ ≤ 0.25 := hcap (by linarith only [h₄])
    linarith only [hbound hw, hhalf, h₅]
  · have hw : ξ ≤ (1-β)/3 :=
      hcap (by linarith only [mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr hβ.2)])
    exact (hbound hw).trans (reserve_wide hβ)

theorem rate_reserve (hq : admissible q) (hT : 0.24 ≤ T q)
    (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β))) :
    (1+ξ)*rate q (-Real.log β+ξ) ≤ β-1-Real.log β := by
  rcases le_total (T q) (-Real.log β+ξ) with hx | hx
  · refine reserve_affine hβ hξ (rate_mem hq _).1 ?_
    rw [rate, max_eq_left (sub_nonneg.mpr hx)]
    refine (min_le_right _ _).trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.25)).mpr ?_)
    linarith only [hT, Real.add_one_le_exp (-(0.25/4.8)*(-Real.log β+ξ-T q))]
  rw [rate, max_eq_right (sub_nonpos.mpr hx), mul_zero, Real.exp_zero, sub_self,
    zero_div, min_eq_right (by linarith only [hq.1] : 0 ≤ q), mul_zero]
  exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1)

end JointEntropy.Nine
