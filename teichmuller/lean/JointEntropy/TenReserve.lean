import JointEntropy.TenTariff
import JointEntropy.TenRate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! ten-normal.md §6 (8). Two exponential tangents and three logarithm
tangents suffice. In particular the proof uses no interval mesh and no
estimate of q obtained by floating-point optimization. -/
open Set
namespace JointEntropy.Ten

variable {q β ξ : ℝ}

/-- On the active part of the rate, bound the exponential from below
by the tangents at 0 and at -log 2. -/
private theorem reserve_tangents (hT : 0.58 ≤ T q) {x : ℝ} (hx : T q ≤ x) :
    rate q x ≤ 0.32*(x-0.58) ∧ rate q x ≤ 0.16*(x-0.58)+0.1 := by
  let u := -(1.58/3.125)*(x-T q)
  have hu : rate q x ≤ (1-Real.exp u)/1.58 := by
    rw [rate, max_eq_left (sub_nonneg.mpr hx)]
    exact min_le_right _ _
  have h₁ := Real.add_one_le_exp u
  have h₂ := Real.add_one_le_exp (u + Real.log 2)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h₂
  unfold u at hu h₁ h₂
  constructor
  · refine hu.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 1.58)).mpr ?_)
    linarith only [hT, h₁]
  · refine hu.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 1.58)).mpr ?_)
    linarith only [hT, h₂, Real.log_two_gt_d9]

private theorem reserve_active (hq : admissible q) (hT : 0.58 ≤ T q)
    (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β)))
    (hx : T q ≤ -Real.log β + ξ) :
    (1+ξ)*rate q (-Real.log β+ξ) ≤ β-1-Real.log β := by
  have hp := (rate_mem hq (-Real.log β+ξ)).1
  obtain ⟨h₁, h₂⟩ := reserve_tangents hT hx
  have hlow {w : ℝ} (hw : ξ ≤ w) :
      (1+ξ)*rate q (-Real.log β+ξ) ≤ (1+w)*(0.16*(-Real.log β+w-0.58)+0.1) :=
    mul_le_mul (add_le_add le_rfl hw) (h₂.trans (by linarith only [hw])) hp
      (add_nonneg zero_le_one (hξ.1.trans hw))
  have hhigh {w : ℝ} (hw : ξ ≤ w) :
      (1+ξ)*rate q (-Real.log β+ξ) ≤ (1+w)*(0.32*(-Real.log β+w-0.58)) :=
    mul_le_mul (add_le_add le_rfl hw) (h₁.trans (by linarith only [hw])) hp
      (add_nonneg zero_le_one (hξ.1.trans hw))
  have hcap {w : ℝ} (hw : 0.173*(1-β) ≤ w*β) : ξ ≤ w :=
    (hξ.2.trans (min_le_right _ _)).trans ((div_le_iff₀ hβ.1).mpr hw)
  -- The supporting lines to -log at 1/4, 1/2, and 1.
  have h₄ : 2.38 - 4*β ≤ -Real.log β := by
    have h := Real.log_le_sub_one_of_pos (mul_pos
      (show (0:ℝ) < 2^2 by norm_num) hβ.1)
    rw [Real.log_mul (by norm_num) hβ.1.ne', Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have hhalf : 1.69 - 2*β ≤ -Real.log β := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hβ.1)
    rw [Real.log_mul (by norm_num) hβ.1.ne'] at h
    linarith only [h, Real.log_two_gt_d9]
  rcases le_total β 0.25 with h | h
  · have hw : ξ ≤ 0.7 := (hξ.2.trans (min_le_left _ _)).trans
      (by linarith only [Real.log_two_lt_d9])
    linarith only [hlow hw, h₄, h]
  rcases le_total β 0.30 with h' | h'
  · have hw : ξ ≤ 0.52 := hcap (by linarith only [h])
    linarith only [hlow hw, h₄, h']
  rcases le_total β 0.35 with h'' | h''
  · have hw : ξ ≤ 0.405 := hcap (by linarith only [h'])
    linarith only [hlow hw, h₄, h'']
  rcases le_total β 0.50 with h₅ | h₅
  · have hw : ξ ≤ 0.322 := hcap (by linarith only [h''])
    linarith only [hhigh hw, hhalf, h₅]
  · have hw : ξ ≤ 0.173 := hcap (by linarith only [h₅])
    linarith only [hhigh hw, hhalf, Real.log_le_sub_one_of_pos hβ.1]

theorem rate_reserve (hq : admissible q) (hT : 0.58 ≤ T q)
    (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β))) :
    (1+ξ)*rate q (-Real.log β+ξ) ≤ β-1-Real.log β := by
  rcases le_total (T q) (-Real.log β+ξ) with hx | hx
  · exact reserve_active hq hT hβ hξ hx
  rw [rate, max_eq_right (sub_nonpos.mpr hx), mul_zero, Real.exp_zero, sub_self,
    zero_div, min_eq_right (by linarith only [hq.1] : 0 ≤ q), mul_zero]
  exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1)

end JointEntropy.Ten
