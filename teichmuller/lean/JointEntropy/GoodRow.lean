import JointEntropy.BudgetDefs
import JointEntropy.CutPsi
import JointEntropy.Demand

/-! Good rows in seven-next.md §3. The displacement is zero, so their only
extra charge is the linear term b e l. No division by a row mass is needed. -/

namespace JointEntropy

private theorem exp_remainder {x : ℝ} (hx : 0 ≤ x) :
    x - x^2/2 ≤ 1 - Real.exp (-x) := by
  let f (t : ℝ) := (1 - Real.exp (-t)) - (t - t^2/2)
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (-t) - 1 + t)
      (convex_Ici _) (by unfold f; fun_prop) ?_ ?_
    · intro t _
      have h₁ := ((hasDerivAt_id' t).neg.exp).const_sub 1
      have h₂ := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)
      apply HasDerivAt.hasDerivWithinAt
      convert h₁.sub h₂ using 1
      norm_num
      ring
    · intro t _
      linarith only [Real.add_one_le_exp (-t)]
  have h := hm (Set.mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [show f 0 = 0 by simp [f]] at h
  exact sub_nonneg.mp h

variable {F a b e : ℝ}

private theorem good_refund (hF : 1 ≤ F) (ha : 0 < a) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (he : 0 ≤ e) :
    b*refund F a e ≤ a*(1-Real.exp (-(b*e)/(F*a))) := by
  have hF0 := zero_lt_one.trans_le hF
  have hb0 := hb.1
  have hbe : b*e ≤ e := mul_le_of_le_one_left he hb.2
  have hq := exp_remainder (by positivity : 0 ≤ b*e/(F*a))
  rw [neg_div]
  calc
    _ = b*e/F * (1 - e/(2*F*a)) := by unfold refund; ring
    _ ≤ b*e/F * (1 - b*e/(2*F*a)) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right hbe (by positivity)) _) (by positivity)
    _ = a * (b*e/(F*a) - (b*e/(F*a))^2/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hq ha.le

/-- The conditional good-row contribution dominates b times the uniform
refund. This inequality still holds for both endpoints of the mass interval. -/
theorem good_row {F h s a b e l : ℝ} (hF : 1 ≤ F) (ha : 0 < a) (ha' : a = 1-F*h)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ e) (hl : 0 ≤ l) :
    b*refund F a e ≤ rowTerm F h s l 0 + b*e*l := by
  have hr : rowTerm F h s l 0 = a * cutPsi F l := by
    rw [rowTerm, ha']
    simp only [mul_zero, zero_div, zero_sub, sub_zero, add_zero, cutPsi]
    ring
  rw [hr]
  exact (good_refund hF ha hb he).trans (cutPsi_lower hF ha (mul_nonneg hb.1 he) hl)

end JointEntropy
