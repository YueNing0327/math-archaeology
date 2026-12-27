import JointEntropy.RampDefs

/-! An envelope for a ramp price after multiplication by its two
geometric widths. It stays valid when either limiting width is zero. -/
open Set
namespace JointEntropy.Grid.Ramp

theorem weighted_price_abs {r a b w v p : ℝ} (hr : 9 ≤ r) (hw : w ∈ Icc (0:ℝ) a)
    (hv : v ∈ Icc (0:ℝ) b) (hp : 0 ≤ p) :
    |v*(w*midRowPrice r (Real.log a - p/a - Real.log b))| ≤
      a*b + 3*(b*|a*Real.log a| + b*p + a*|b*Real.log b|) := by
  have ha := hw.1.trans hw.2
  have hb := hv.1.trans hv.2
  have hp' : a * |p/a| ≤ p := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact hp
    rw [abs_of_nonneg (div_nonneg hp ha), mul_div_cancel₀ _ h.ne']
  have ht := (abs_sub (Real.log a - p/a) (Real.log b)).trans
    (add_le_add (abs_sub (Real.log a) (p/a)) le_rfl)
  have hprice := (abs_midRowPrice_le hr _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by norm_num)))
  rw [abs_mul, abs_of_nonneg hv.1, abs_mul, abs_of_nonneg hw.1, ← mul_assoc,
    abs_mul a, abs_of_nonneg ha, abs_mul b, abs_of_nonneg hb]
  refine (mul_le_mul (mul_le_mul hv.2 hw.2 hw.1 hb) hprice (abs_nonneg _)
    (mul_nonneg hb ha)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp' hb]

end JointEntropy.Grid.Ramp
