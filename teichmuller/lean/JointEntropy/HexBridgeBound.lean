import JointEntropy.HexBudgetDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! An upper bound for the projection term valid before any cell rounding.
The infinite cutoff (η = 0) is handled directly, not by continuity in η. -/

namespace JointEntropy.Hex

private theorem wide_mix {γ τ x : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) (1/2)) (hx : 3*τ ≤ x) :
    (1-0.65)*(1+τ)^γ + 0.65*((1+τ)/(1+x))^γ ≤ 1 := by
  have hτ0 := hτ.1
  have hx0 : 0 ≤ x := by linarith only [hx, hτ0]
  have hden : 0 < 1+x := by positivity
  have hmean : (1-0.65)*(1+τ) + 0.65*((1+τ)/(1+x)) ≤ 1 := by
    rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ hden]
    linarith only [mul_le_mul_of_nonneg_right hτ.2 hx0, hx, hτ0]
  have hj := (Real.concaveOn_rpow hγ.1 hγ.2).2
    (Set.mem_Ici.mpr (show 0 ≤ 1+τ by positivity))
    (Set.mem_Ici.mpr (show 0 ≤ (1+τ)/(1+x) by positivity))
    (by norm_num : (0:ℝ) ≤ 1-0.65) (by norm_num : (0:ℝ) ≤ 0.65) (by norm_num)
  simp only [smul_eq_mul] at hj
  exact hj.trans (Real.rpow_le_one (by positivity) hmean hγ.1)

/-- The same bound holds for all exponents at least one and z at least two. -/
theorem wideD_le_one_of_pos {η p z : ℝ} (hp : 1 ≤ p) (hz : 2 ≤ z)
    (hη : η = 0 ∨ 3 ≤ η*11.70) : wideD η p z ≤ 1 := by
  have hp0 := zero_lt_one.trans_le hp
  have hz0 : 0 < z := by linarith only [hz]
  have hγ : midShortGamma p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hp0).mpr hp), sub_le_self _ (by positivity)⟩
  have hzp : 2 ≤ z^p :=
    hz.trans (Real.self_le_rpow_of_one_le (by linarith only [hz]) hp)
  have hτ : 1/z^p ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hzp⟩
  unfold wideD Grid.Adaptive.D₀
  simp only [Grid.Refined.plan]
  rcases hη with h | h
  · rw [ite_eq_left h, add_zero]
    have hpow := Real.rpow_le_self_of_one_le (le_add_of_nonneg_right hτ.1) hγ.2
    linarith only [hpow, hτ.2]
  · have hpos : 0 < η := by linarith only [h]
    rw [ite_eq_right hpos.ne']
    apply wide_mix hγ hτ
    rw [Real.div_rpow (by positivity) hz0.le, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (h.trans (Real.self_le_rpow_of_one_le (by linarith only [h]) hp)) (by positivity)

theorem wideD_le_one {η p z : ℝ} (hp : p ∈ Set.Icc (7.91633:ℝ) 7.916331)
    (hz : 2.78 ≤ z) (hη : η = 0 ∨ 3 ≤ η*11.70) : wideD η p z ≤ 1 :=
  wideD_le_one_of_pos (by linarith only [hp.1]) (by linarith only [hz]) hη

end JointEntropy.Hex
