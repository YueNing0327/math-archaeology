import JointEntropy.MidBridge

/-! Exact comparisons for the finite large-height strip. The lower bound
for s uses the same x₀ in both occurrences of a monotone factor. -/
namespace JointEntropy.Cert
open MidTall

variable {p z x₀ : ℝ}

private theorem factor_mono {y r : ℝ} (hr : r ≤ 1) (hx : 0 < x₀) (hxy : x₀ ≤ y) :
    x₀ / (1+x₀)^r ≤ y / (1+y)^r := by
  have hy := hx.trans_le hxy
  have h₁ : 1 ≤ (1+y)/(1+x₀) :=
    (one_le_div (by positivity : 0 < 1+x₀)).mpr (add_le_add_right hxy _)
  have h₂ : (1+y)/(1+x₀) ≤ y/x₀ := by
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith only [hxy]
  have h := (Real.rpow_le_self_of_one_le h₁ hr).trans h₂
  rw [Real.div_rpow (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hx] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm x₀]
  exact h

theorem tall_s_lower (hp : 1 < p) (hz : 0 < z) (hx : 0 < x₀) (hx' : x₀ ≤ x p z) :
    0.52/0.818 * X p z * x₀ / (1+x₀)^gamma p - tau p z ≤ s p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : gamma p ≤ 1 := sub_le_self _ (by positivity)
  have hX : 0 < X p z := by unfold X tau; positivity
  unfold s Y
  refine sub_le_sub ?_ le_rfl
  calc
    _ = 0.52/0.818 * X p z * (x₀ / (1+x₀)^gamma p) := by ring
    _ ≤ 0.52/0.818 * X p z * (x p z / (1+x p z)^gamma p) :=
      mul_le_mul_of_nonneg_left (factor_mono hγ hx hx') (by positivity)
    _ = _ := by ring

theorem tall_tau_eq (_hp : 1 < p) (hz : 0 < z) :
    tau p z = x p z / (0.818*11.48:ℝ)^p := by
  unfold tau x
  rw [show 0.818*11.48/z = 0.818*11.48*(1/z) by ring,
    Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel_left₀ _ (by positivity)]

theorem tall_inv_eq (hp : 1 < p) (hz : 2.05 ≤ z) :
    1/z = min (1/2.05) ((x p z)^(1/p)/(0.818*11.48)) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hp0 := zero_lt_one.trans hp
  have h : (x p z)^(1/p)/(0.818*11.48) = 1/z := by
    rw [x, one_div p, Real.rpow_rpow_inv (by positivity) hp0.ne']
    field_simp
  rw [h, min_eq_right (one_div_le_one_div_of_le (by norm_num) hz)]

theorem tall_inv_le (hp : 1 < p) (hz : 2.05 ≤ z) :
    1/z ≤ min (1/2.05) ((x p z)^(1/p)/(0.818*11.48)) :=
  (tall_inv_eq hp hz).le

theorem tall_h₂_nonneg (hp : 1 < p) (hz : 0 < z) : 0 ≤ h₂ p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one hp0).mpr (by simpa))
  have hx : 0 < x p z := by unfold x; positivity
  have hX : 0 < X p z := by unfold X tau; positivity
  have hR : R p z ≤ 1 := by
    rw [R, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hγ.le)
  unfold h₂
  have := sub_nonneg.mpr hR
  positivity

end JointEntropy.Cert

