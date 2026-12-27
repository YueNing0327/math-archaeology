import JointEntropy.OctBudgetDefs
import JointEntropy.NineCheckShortReal

/-! The low-height boxes need *both* corners for the first height. Its
secant decreases in z^p and increases in γ. For the second height an upper
bound suffices; the multiplier is 11.63, not the scaled length 0.695·11.63. -/
namespace JointEntropy.Oct.Check

variable {p z : ℝ}

theorem short_H₁_lower {Z g : ℝ} (hp : 1 < p) (hz : 0 < z)
    (hZ : z^p ≤ Z) (hg : 0 < g) (hg' : g ≤ midShortGamma p) :
    ((1+Z)^g-1)/(Z*g) ≤ H₁ p z :=
  Nine.Check.short_H₁_lower hp hz hZ hg hg'

private theorem short_recip (hp : 1 < p) (hz : 0 < z) :
    1 / midShortQ p z = (1+1/z^p)^midShortGamma p / z := by
  have hg : (z^p)^midShortGamma p = z^p/z := by
    rw [← Real.rpow_mul hz.le, midShortGamma, mul_sub, mul_one,
      mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_sub_one hz.ne']
  rw [midShortQ, midShortR, show 1+1/z^p = (1+z^p)/z^p by field_simp; ring,
    Real.div_rpow (by positivity) (by positivity), hg, Real.rpow_neg (by positivity)]
  field_simp

private theorem gross_eq (hz : 0 < z) :
    gross p z = (1+(z/(0.695*11.63))^p)^(-midShortGamma p) := by
  rw [Real.div_rpow hz.le (by positivity)]
  rfl

theorem short_H₂_upper (hp : 1 < p) (hz : 0 < z) :
    H₂ p z ≤ 0.55/0.695 * (1+1/z^p)^midShortGamma p * (z/(0.695*11.63))^(p-1) := by
  have hγ : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have hr : 0 < z/(0.695*11.63) := by positivity
  have hu := Real.rpow_pos_of_pos hr p
  have hdisc : 1 - gross p z ≤ midShortGamma p * (z/(0.695*11.63))^p := by
    rw [gross_eq hz, Real.rpow_def_of_pos (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(z/(0.695*11.63))^p)
    linarith only [mul_le_mul_of_nonneg_left hlog hγ.le,
      Real.add_one_le_exp (Real.log (1+(z/(0.695*11.63))^p) * -midShortGamma p)]
  rw [H₂, ← div_div, div_eq_mul_one_div (_ / midShortGamma p), short_recip hp hz]
  calc
    _ ≤ 0.55*11.63*(midShortGamma p*(z/(0.695*11.63))^p)/midShortGamma p *
        ((1+1/z^p)^midShortGamma p/z) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdisc (by norm_num)) hγ.le) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one hr.ne']
      field_simp

theorem short_S_eq (hp : 1 < p) (hz : 0 < z) :
    S p z = 0.55*11.63*(1+(z/(0.695*11.63))^p)^(-midShortGamma p) *
      (1+1/z^p)^midShortGamma p/z - 1/z^p := by
  have hR : midShortR p z / midShortQ p z = 1/z^p := by
    have hpos : 0 < midShortR p z := by unfold midShortR; positivity
    unfold midShortQ
    field_simp
  rw [S, sub_div, hR, gross_eq hz, div_eq_mul_one_div (0.55*11.63*_ : ℝ), short_recip hp hz]
  ring

end JointEntropy.Oct.Check
