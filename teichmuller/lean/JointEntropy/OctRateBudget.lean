import JointEntropy.OctRate
import JointEntropy.OctDual
import JointEntropy.NegativePrice

/-! The entropy curvature is at least 4.12. Its product with the slope
cap 0.613 exceeds 2, so the exponential bound applies at the original
delay T q without any adjustment to the quadratic. -/
namespace JointEntropy.Oct
open Set

variable {a q : ℝ}

/-- The derivative of the difference is -log(1-x) - x ≥ 0. -/
private theorem entropy_quadratic {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    x^2/2 ≤ (1-x)*Real.log (1-x) + x := by
  let f (y : ℝ) := (1-y)*Real.log (1-y) + y - y^2/2
  have hd (y : ℝ) (hy : y < 1) : HasDerivAt f (-Real.log (1-y) - y) y := by
    have hi := hasDerivAt_id' y
    have he := (Real.hasDerivAt_mul_log (sub_pos.mpr hy).ne').comp y (hi.const_sub 1)
    convert (he.add hi).sub ((hi.pow 2).div_const 2) using 1
    · rfl
    · norm_num
  have hmon : MonotoneOn f (Iio 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => -Real.log (1-y) - y)
      (convex_Iio _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y < 1 := interior_subset hy
    linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr hy')]
  have h := hmon (mem_Iio.mpr zero_lt_one) (mem_Iio.mpr hx.2) hx.1
  rw [show f 0 = 0 by simp [f]] at h
  exact sub_nonneg.mp h

theorem E_quadratic (ha : a ∈ Icc (0:ℝ) 0.613) : 4.12 * a^2 / 2 ≤ E a := by
  have ht := entropy_quadratic (x := 0.10*a)
    ⟨mul_nonneg (by norm_num) ha.1, by linarith only [ha.2]⟩
  unfold E
  linarith only [ht]

theorem B_quadratic (hq : admissible q) (t : ℝ) :
    B q t ≤ negativePrice 0.613 (T q) 4.12 t := by
  have hr := rate_mem hq t
  have ha : rate q t ∈ Icc (0:ℝ) 0.613 := ⟨hr.1, hr.2.trans (hq.2.trans (by norm_num))⟩
  exact (sub_le_sub le_rfl (E_quadratic ha)).trans
    (negativePrice_affine_le (by norm_num) ha (T q) t)

theorem B_exp (hq : admissible q) (t : ℝ) :
    B q t ≤ 0.613 * (t-1+Real.exp (-t)) := by
  have hT : 0 ≤ T q := le_trans (by norm_num) (T_bounds hq).1
  exact (B_quadratic hq t).trans (negativePrice_exp_bound
    ⟨by norm_num, le_rfl⟩ hT (by norm_num) (by norm_num) t)

end JointEntropy.Oct


