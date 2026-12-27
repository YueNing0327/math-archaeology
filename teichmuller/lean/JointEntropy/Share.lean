import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Seven-next §1, physical endpoint sharing at A = 11.14, α = 0.70. -/

namespace JointEntropy

/-- For a normalized base at least x, use p ≤ 50/7 and compare integer powers
of rational endpoints. Neither the exponent nor the base is sampled. -/
private theorem share_lower {p x y t : ℝ} (hp : p ∈ Set.Icc (7.140 : ℝ) 7.141)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : 0 ≤ y) (ht : x ≤ t)
    (hpow : y^7 ≤ x^50) : y ≤ t^p := by
  calc
    y ≤ x^((50:ℝ)/7) := by
      apply (Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hx.1.le _) (by norm_num : (0:ℝ) < 7)).mp
      rw [← Real.rpow_mul hx.1.le, div_mul_cancel₀ _ (by norm_num : (7:ℝ) ≠ 0)]
      norm_num
      exact hpow
    _ ≤ x^p := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith only [hp.2])
    _ ≤ t^p := Real.rpow_le_rpow hx.1.le ht (by linarith only [hp.1])

/-- The same endpoint share works throughout the closed exponent window. -/
theorem seven_share {p : ℝ} (hp : p ∈ Set.Icc (7.140:ℝ) 7.141) :
    let A₀ := 12*Real.log 2
    1 ≤ A₀ ∧ A₀+2 ≤ 11.14 ∧ 0.70*(11.14:ℝ)^p ≤ (A₀+2)^p + A₀^p - 1 := by
  intro A₀
  have hmin : 8.3177 ≤ A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  refine ⟨by linarith only [hmin], by unfold A₀; linarith only [Real.log_two_lt_d9], ?_⟩
  have hA : 0 < A₀ := by linarith only [hmin]
  have hB : (0:ℝ) < 11.14 := by norm_num
  have hbig : 0.578 ≤ ((A₀+2)/11.14)^p :=
    share_lower (x := 0.92615) hp (by norm_num) (by norm_num)
      ((le_div_iff₀ hB).mpr (by linarith only [hmin])) (by norm_num)
  have hsmall : 0.124 ≤ (A₀/11.14)^p :=
    share_lower (x := 0.7466) hp (by norm_num) (by norm_num)
      ((le_div_iff₀ hB).mpr (by linarith only [hmin])) (by norm_num)
  have hunit : ((1:ℝ)/11.14)^p ≤ 0.001 := by
    calc
      _ ≤ ((1:ℝ)/11.14)^(7:ℝ) := Real.rpow_le_rpow_of_exponent_ge
        (by norm_num) (by norm_num) (by linarith only [hp.1])
      _ ≤ _ := by norm_num
  rw [Real.div_rpow (by positivity) hB.le] at hbig
  rw [Real.div_rpow hA.le hB.le] at hsmall
  rw [Real.div_rpow zero_le_one hB.le, Real.one_rpow] at hunit
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hB p)).mp
  rw [sub_div, add_div]
  linarith only [hbig, hsmall, hunit]

end JointEntropy
