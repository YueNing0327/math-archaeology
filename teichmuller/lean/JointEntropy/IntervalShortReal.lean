import JointEntropy.MidBridge
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Real inequalities for the bounded short-height strip. The height h
decreases with the power Z and increases with the exponent γ. The auxiliary
scale Λ enters R but does not replace the physical multiplier 11.48. -/
noncomputable section
namespace JointEntropy.Cert
open MidTall Set

private theorem gamma_mem {p : ℝ} (hp : 1 < p) : gamma p ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp),
    sub_le_self _ (div_nonneg zero_le_one (zero_lt_one.trans hp).le)⟩

private theorem h_secant {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = ((1+z^p)^(gamma p)-1) / (z^p * gamma p) := by
  have hγ := (gamma_mem hp).1
  change (1-(1+z^p)^(-gamma p))/(gamma p*(z^p*(1+z^p)^(-gamma p))) = _
  rw [Real.rpow_neg (by positivity)]
  field_simp

/-- The lower endpoint of the Z interval and the upper endpoint of the
γ interval suffice. Neither interval is required to have positive width. -/
theorem short_h_upper {p z Z g : ℝ} (hp : 1 < p) (hz : 0 < z) (hZ : 0 < Z)
    (hZ' : Z ≤ z^p) (hg : gamma p ≤ g) :
    midShortH p z ≤ ((1+Z)^g-1)/(Z*g) := by
  obtain ⟨hγ, hγ1⟩ := gamma_mem hp
  have hg0 := hγ.trans_le hg
  have hz' := Real.rpow_pos_of_pos hz p
  have h₁ := (Real.concaveOn_rpow hγ.le hγ1).slope_anti (mem_Ici.mpr zero_le_one)
    (show 1+Z ∈ Ici (0:ℝ) \ {1} by constructor <;> simp <;> linarith)
    (show 1+z^p ∈ Ici (0:ℝ) \ {1} by constructor <;> simp <;> linarith)
    (add_le_add_right hZ' 1)
  simp only [slope_def_field, Real.one_rpow, add_sub_cancel_left] at h₁
  have h₂ := (convexOn_rpow_left (by positivity : 0 < 1 + Z)).secant_mono
    (mem_univ 0) (mem_univ _) (mem_univ _) hγ.ne' hg0.ne' hg
  simp only [Real.rpow_zero, sub_zero] at h₂
  rw [h_secant hp hz]
  calc
    _ = ((1+z^p)^(gamma p)-1) / z^p / gamma p := by ring
    _ ≤ ((1+Z)^(gamma p)-1) / Z / gamma p := div_le_div_of_nonneg_right h₁ hγ.le
    _ = ((1+Z)^(gamma p)-1) / gamma p / Z := div_right_comm _ _ _
    _ ≤ ((1+Z)^g-1) / g / Z := div_le_div_of_nonneg_right h₂ hZ.le
    _ = _ := by ring

private theorem aux_discount {p z : ℝ} (hz : 0 < z) :
    R p z = (1+(z/(0.818*11.48))^p)^(-gamma p) := by
  rw [R, x, Real.div_rpow (by positivity) hz.le, one_div, inv_div,
    Real.div_rpow hz.le (by positivity)]

theorem short_h₂_upper {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    midShortH₂ p z ≤ 0.52/0.818 * X p z * (z/(0.818*11.48))^(p-1) := by
  have hγ := (gamma_mem hp).1
  have hX : 0 < X p z := by unfold X tau; positivity
  have hr : 0 < z/(0.818*11.48) := by positivity
  have hu := Real.rpow_pos_of_pos hr p
  have hdisc : 1 - R p z ≤ gamma p * (z/(0.818*11.48))^p := by
    rw [aux_discount hz, Real.rpow_def_of_pos (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(z/(0.818*11.48))^p)
    linarith only [mul_le_mul_of_nonneg_left hlog hγ.le,
      Real.add_one_le_exp (Real.log (1+(z/(0.818*11.48))^p) * -gamma p)]
  rw [(mid_coefficients_eq hp hz).2.1, h₂]
  calc
    _ ≤ 0.52*11.48*(gamma p*(z/(0.818*11.48))^p)*X p z/(gamma p*z) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdisc (by norm_num)) hX.le) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one hr.ne']
      field_simp

theorem short_s_eq {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    midShortS p z = 0.52*11.48*(1+(z/(0.818*11.48))^p)^(-gamma p)*X p z/z - 1/z^p := by
  have hr : midShortRΛ p z = (1+(z/(0.818*11.48))^p)^(-gamma p) := by
    rw [Real.div_rpow hz.le (by positivity)]
    rfl
  have ht : tau p z = 1/z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hQ : 1 / midShortQ p z = X p z / z := by
    have hg : (z^p)^gamma p = z^p/z := by
      rw [← Real.rpow_mul hz.le, gamma, mul_sub, mul_one,
        mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_sub_one hz.ne']
    change 1/(z^p*(1+z^p)^(-gamma p)) = _
    rw [X, ht, show 1+1/z^p = (1+z^p)/z^p by field_simp; ring,
      Real.div_rpow (by positivity) (by positivity), hg, Real.rpow_neg (by positivity)]
    field_simp
  have hR : midShortR p z / midShortQ p z = 1/z^p := by
    have hpos : 0 < midShortR p z := by unfold midShortR; positivity
    unfold midShortQ
    field_simp
  rw [midShortS, sub_div, hR, hr, div_eq_mul_one_div (0.52*11.48*_ : ℝ), hQ]
  ring

end JointEntropy.Cert
