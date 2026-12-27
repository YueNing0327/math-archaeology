import JointEntropy.NineShortTailCoeff
import JointEntropy.NineShortTailEndpoint

/-! Both nonzero endpoints of the nine-dimensional short-price budget,
including the knee from actual compression. -/

open Set
namespace JointEntropy.Nine

variable {p z b : ℝ}

/-- The same estimates cover the entire intervening interval. -/
theorem short_tail_interval (hp : p ∈ Icc (6.409:ℝ) 6.410)
    (hz : z ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioc (0:ℝ) 1) :
    0 < 1-H₁ p z ∧ ∀ x ∈ Icc (1/9:ℝ) (1/2), Endpoint p z b x := by
  obtain ⟨hZ, hh, ha, hs, _, hj, hd⟩ := tail_coefficients hp hz
  exact ⟨by linarith only [ha,hZ.1], fun _ hx => tail_endpoint hZ hh ha hs hj hd hb hx⟩

theorem short_tail (hp : p ∈ Icc (6.409:ℝ) 6.410)
    (hz : z ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioc (0:ℝ) 1) :
    Small p z b := by
  obtain ⟨ha, he⟩ := short_tail_interval hp hz hb
  have hρ : rho ∈ Icc (1/9:ℝ) (1/2) := by
    have hc : 0 < 12*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    unfold rho
    constructor
    · rw [le_div_iff₀ hc]
      linarith only [Real.log_two_lt_d9]
    · rw [div_le_iff₀ hc]
      linarith only [Real.log_two_gt_d9]
  exact ⟨ha, he _ hρ, he _ (right_mem_Icc.mpr (by norm_num))⟩

end JointEntropy.Nine
