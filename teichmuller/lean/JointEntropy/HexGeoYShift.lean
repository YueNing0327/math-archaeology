import JointEntropy.HexGeoDefs

/-! Six-small-geometry §3: curvature and slope control for the shift T. -/
namespace JointEntropy.Hex.Eval
open Real Set

private theorem shift_ordered_sq {u y z : ℝ} (hu : u ∈ Icc 0 0.6932)
    (hz : 0 ≤ z) (hzy : z ≤ y) :
    (shift y u - shift z u)^2 ≤ 1.851^2*(y-z)^2 := by
  have h0 : 0 ≤ 0.157+u := by linarith only [hu.1]
  have htan := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-y)) (Real.exp_pos (-z)).le
  rw [← Real.exp_add, show -z+(z-y) = -y by ring] at htan
  have hr : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hgap : Real.exp (-z) - Real.exp (-y) ≤ y-z := by
    linarith only [htan, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hzy)]
  have hgap0 := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hzy))
  have hshift : 0 ≤ shift y u - shift z u := by
    unfold shift
    linarith only [hzy, mul_nonneg hgap0 h0]
  have hbound : shift y u - shift z u ≤ 1.851*(y-z) := by
    have h1 : 0.157+u ≤ 0.851 := by linarith only [hu.2]
    unfold shift
    linarith only [mul_le_mul hgap h1 h0 (sub_nonneg.mpr hzy)]
  rw [← mul_pow]
  exact pow_le_pow_left₀ hshift hbound 2

theorem shift_lipschitz_sq {u y z : ℝ} (hu : u ∈ Icc 0 0.6932)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (shift y u - shift z u)^2 ≤ 1.851^2*(y-z)^2 := by
  rcases le_total z y with h | h
  · exact shift_ordered_sq hu hz h
  rw [sub_sq_comm (shift y u), sub_sq_comm y]
  exact shift_ordered_sq hu hy h

theorem shift_concave {u l r : ℝ} (hu : u ∈ Icc 0 0.6932) :
    ConcaveOn ℝ (Icc l r) (fun y => shift y u) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y _ z _ a b ha hb hab
  have h := convexOn_exp.2 (mem_univ (-y)) (mem_univ (-z)) ha hb hab
  simp only [smul_eq_mul, mul_neg, ← neg_add] at h
  simp only [smul_eq_mul, shift]
  have h0 : 0 ≤ 0.157+u := by linarith only [hu.1]
  linarith only [mul_le_mul_of_nonneg_right h h0, congrArg (fun t => t*(0.157+u)) hab]

end JointEntropy.Hex.Eval
