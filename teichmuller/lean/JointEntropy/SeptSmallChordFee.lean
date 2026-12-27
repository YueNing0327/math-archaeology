import JointEntropy.SeptDefs

/-! On each of the two chords of seven-next-small §4 the movement fee is
affine in the displaced fraction. The branches agree at 1/(1+A₀). -/
open Set
namespace JointEntropy.Sept

private theorem base_gt_one : 1 < A₀ := by
  unfold A₀
  linarith only [Real.log_two_gt_d9]

private theorem chord_sign {l : ℝ} (x : ℝ) :
    0.112*(x*l)+(3.334-0.112)/(A₀-1)*(l-2*(x*l))-3.334*(x*l) =
      (3.334-0.112)/(A₀-1)*l*(1+A₀)*(knee-x) := by
  have h1 : 0 < A₀-1 := sub_pos.mpr base_gt_one
  have h2 : 0 < 1+A₀ := by linarith only [base_gt_one]
  unfold knee
  field_simp
  ring

private theorem branch_left {l x : ℝ} (hl : 0 < l) (hx : x ≤ knee) :
    moveFee l (x*l) = 3.334*(x*l) := by
  have h1 : 0 < A₀-1 := sub_pos.mpr base_gt_one
  have h2 : 0 < 1+A₀ := by linarith only [base_gt_one]
  apply min_eq_left
  rw [← sub_nonneg, chord_sign]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hx)

private theorem branch_right {l x : ℝ} (hl : 0 < l) (hx : knee ≤ x) :
    moveFee l (x*l) = 0.112*(x*l)+(3.334-0.112)/(A₀-1)*(l-2*(x*l)) := by
  have h1 : 0 < A₀-1 := sub_pos.mpr base_gt_one
  have h2 : 0 < 1+A₀ := by linarith only [base_gt_one]
  apply min_eq_right
  rw [← sub_nonpos, chord_sign]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)

theorem chord_fee {l x y w u : ℝ} (hl : 0 < l) (hu : u ∈ Icc x y)
    (hside : y ≤ knee ∨ knee ≤ x) (hw : (1-w)*x+w*y = u) :
    moveFee l (u*l) = (1-w)*moveFee l (x*l) + w*moveFee l (y*l) := by
  rcases hside with h | h
  · rw [branch_left hl (hu.2.trans h), branch_left hl (hu.1.trans (hu.2.trans h)),
        branch_left hl h, ← hw]
    ring
  · rw [branch_right hl (h.trans hu.1), branch_right hl h,
        branch_right hl ((h.trans hu.1).trans hu.2), ← hw]
    ring

theorem chord_fee_zero {l : ℝ} (hl : 0 < l) : moveFee l 0 = 0 := by
  have h : 0 ≤ knee := div_nonneg zero_le_one (by linarith only [base_gt_one])
  simpa only [zero_mul, mul_zero] using branch_left hl h

end JointEntropy.Sept
