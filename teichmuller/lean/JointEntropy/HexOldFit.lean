import JointEntropy.GridLoss
import JointEntropy.GridShares

/-! The original height kernel bounds every refined loss uniformly up
to the chosen cutoff. No cancellation of r = 1-u is needed. -/
open Set
namespace JointEntropy.Hex

variable {p ξ u y : ℝ}

theorem old_nonneg (hp : 1 < p) (hξ : 0 ≤ ξ) :
    0 ≤ (1-Grid.disc p ξ)/Grid.gamma p :=
  div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right hξ) (neg_nonpos.mpr (Grid.gamma_pos hp).le)))
    (Grid.gamma_pos hp).le

theorem old_fit (hp : 1 < p) (_hξ : 0 ≤ ξ) (hu : u ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) ξ) :
    (1-u)*(Grid.disc p (y*(1-u)^p)-Grid.disc p y) ≤
      ((1-Grid.disc p ξ)/Grid.gamma p)*kernel p u := by
  have hr := sub_nonneg.mpr hu.2
  have hpow := Real.rpow_nonneg hr p
  have hrest := sub_nonneg.mpr
    (Real.rpow_le_one hr (sub_le_self _ hu.1) (zero_lt_one.trans hp).le)
  have hc := (Grid.disc_convex hp).2 (mem_Ici.mpr hy.1) (mem_Ici.mpr (le_refl (0:ℝ)))
    hpow hrest (by ring)
  have hd : Grid.disc p ξ ≤ Grid.disc p y :=
    Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one hy.1)
      (add_le_add_right hy.2 _) (neg_nonpos.mpr (Grid.gamma_pos hp).le)
  have hzero : Grid.disc p 0 = 1 := by simp [Grid.disc]
  simp only [smul_eq_mul, mul_zero, add_zero, hzero, mul_one] at hc
  rw [mul_comm _ y] at hc
  have hs := mul_le_mul_of_nonneg_right hd hrest
  calc
    _ ≤ (1-u)*((1-Grid.disc p ξ)*(1-(1-u)^p)) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hc, hs]) hr
    _ = ((1-Grid.disc p ξ)/Grid.gamma p)*kernel p u := by
      change _ = ((1-Grid.disc p ξ)/Grid.gamma p)*(Grid.gamma p*(1-u)*(1-(1-u)^p))
      conv => rhs; rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (Grid.gamma_pos hp).ne']
      ring

end JointEntropy.Hex
