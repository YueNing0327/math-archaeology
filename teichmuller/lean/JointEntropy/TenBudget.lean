import JointEntropy.TenTariff
import JointEntropy.NegativePrice

/-! ten-normal.md §6 (9). The delay 0.58 is used once to replace the
3.125 quadratic cost by a steeper, undelayed quadratic on the entire
capped slope interval. This permits an affine comparison for all t. -/
namespace JointEntropy.Ten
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

theorem E_quadratic (ha : a ∈ Icc (0:ℝ) 0.431) : 3.125 * a^2 / 2 ≤ E a := by
  have ht := entropy_quadratic (x := 1.58*a)
    ⟨mul_nonneg (by norm_num) ha.1, by linarith only [ha.2]⟩
  unfold E
  linarith only [ht]

theorem B_quadratic (hq : admissible q) (hT : 0.58 ≤ T q) (t : ℝ) :
    B q t ≤ negativePrice 0.431 0.58 3.125 t := by
  have ha : rate q t ∈ Icc (0:ℝ) 0.431 := by
    refine ⟨le_min (by linarith only [hq.1]) ?_, (min_le_left _ _).trans hq.2⟩
    refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _)
  refine le_trans ?_ (negativePrice_affine_le (by norm_num) ha 0.58 t)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hT _) ha.1) (E_quadratic ha)

/-- The direct bound with l = 3.125 would require 0.431*3.125 ≥ 2,
which fails. On [0,0.431], the delay absorbs (5-3.125)*a²/2. -/
theorem B_exp (hq : admissible q) (hT : 0.58 ≤ T q) (t : ℝ) :
    B q t ≤ 0.431 * (t-1+Real.exp (-t)) := by
  refine (B_quadratic hq hT t).trans ?_
  refine le_trans ?_ (negativePrice_exp_bound (l := 5) (t₀ := 0)
    ⟨by norm_num, le_rfl⟩ le_rfl (by norm_num) (by norm_num) t)
  obtain ⟨a, ha, he⟩ := negativePrice_attained (by norm_num : (0:ℝ) ≤ 0.431) 0.58 3.125 t
  rw [he]
  refine le_trans ?_ (negativePrice_affine_le (by norm_num) ha 0 t)
  linarith only [mul_le_mul_of_nonneg_left ha.2 ha.1, ha.1]

end JointEntropy.Ten
