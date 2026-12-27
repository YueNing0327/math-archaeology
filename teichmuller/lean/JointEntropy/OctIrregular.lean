import JointEntropy.OctTerminal
import JointEntropy.OctTag
import JointEntropy.OctRateGrowth
import JointEntropy.MidIrregular

/-! Arbitrary measurable normal lines in dimension nine. The curvature
bound is global, including the switches of the capped slope. The two
terminal tests use the actual displacement price 1/6. -/

namespace JointEntropy.Oct
open Set

variable {q p : ℝ}

/-- The rate growth bound is uniform in the lower endpoint, since
the slope is nonnegative and 1/4.12 ≤ 1/4. -/
theorem B_semiconcave (hq : admissible q) :
    ConcaveOn ℝ univ (fun x => B q x - (1/4)*x^2/2) := by
  have hd (x : ℝ) : HasDerivAt (fun y => (1/4)*y^2/2) ((1/4)*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul (1/4)).div_const 2 using 1
    ring
  have h (x : ℝ) := (B_deriv hq x).sub (hd x)
  apply Antitone.concaveOn_univ_of_deriv (fun x => (h x).differentiableAt)
  intro x y hxy
  rw [(h x).deriv, (h y).deriv]
  have hQ : Q (rate q x) ≤ 1/4 := by
    rw [Q, div_le_iff₀ (by norm_num : (0:ℝ) < 4.12)]
    linarith only [(rate_mem hq x).1]
  linarith only [rate_growth hq hxy, mul_le_mul_of_nonneg_right hQ (sub_nonneg.mpr hxy)]

private theorem terminal_line (hg : governs q p) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (δ : ℝ)
    (hδ : δ = Real.log 2*v ∨ δ = (1/6)*(1-v)) :
    kernel p v ≤ irregularLine (B q) v δ := by
  rcases hv.1.eq_or_lt with hv0 | hv0
  · simp [← hv0, kernel, irregularLine]
  have htime : time v ≤ -Real.log v + δ/v := by
    unfold time
    apply add_le_add_right
    rcases hδ with rfl | rfl
    · rw [mul_div_cancel_right₀ _ hv0.ne']
      exact min_le_left _ _
    · exact min_le_right _ _
  have he : v * heightFactor p v = kernel p v := by
    unfold heightFactor kernel
    field_simp
  have hlog : -Real.log (v * Real.exp (-δ/v)) = -Real.log v + δ/v := by
    rw [Real.log_mul hv0.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
    ring
  unfold irregularLine
  rw [← he, hlog]
  exact mul_le_mul_of_nonneg_left
    ((hg.2 v ⟨hv0,hv.2⟩).trans (add_le_add htime (B_mono hg.1 htime))) hv0.le

theorem line_test (hg : governs q p) (hp : 1 < p) : Low.LineTest (tariff hg.1) p := by
  intro A hA hs
  have h := irregular_of_terminal hp hA hs (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (by norm_num : (0:ℝ) ≤ 1/6) (by linarith only [Real.log_two_lt_d9])
    (B_mono hg.1) (B_semiconcave hg.1) (by norm_num) (terminal_line hg)
  rw [minFee_eq_height_of_nonneg hs (by norm_num : (0:ℝ) ≤ 1/6)] at h
  exact h

end JointEntropy.Oct


