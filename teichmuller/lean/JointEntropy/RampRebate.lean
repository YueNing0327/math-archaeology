import JointEntropy.RampDefs

/-! Algebra of the first projection rebate. The unused terms are the
volume deficit N-V and the two line deficits N-M and M-C, each multiplied
by a nonnegative coefficient. -/
open Set
namespace JointEntropy.Grid.Ramp

theorem rebate_balance {d : ℕ} {G G' t θ N V : ℝ} {q q' b b' M C : Fin d → ℝ}
    (_hθ : θ ∈ Icc (0:ℝ) 1) (he : G'-G = 2*t + ∑ j, (q j-q' j))
    (hg : (1-θ)*G' ≤ G) (hd : ∀ j, q' j ≤ q j)
    (hb : ∀ j, (1-θ)*b' j ≤ b j) (hv : V ≤ N)
    (hc : ∀ j, C j ≤ M j) (hm : ∀ j, M j ≤ N) :
    G*V + 2*t*N + (∑ j, (q j*M j - b j*(M j-C j))) ≤
      (1-θ)*(G'*V + (∑ j, (q' j*M j - b' j*(M j-C j)))) +
      θ*(G'*N + ∑ j, q' j*M j) := by
  have h₁ : G*V + (G'-G)*N ≤ (1-θ)*(G'*V) + θ*(G'*N) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hv)]
  have h₂ : (∑ j, (q j*M j - b j*(M j-C j))) ≤
      (1-θ)*(∑ j, (q' j*M j - b' j*(M j-C j))) +
        θ*(∑ j, q' j*M j) + (∑ j, (q j-q' j))*N := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (hd j)) (sub_nonneg.mpr (hm j)),
      mul_nonneg (sub_nonneg.mpr (hb j)) (sub_nonneg.mpr (hc j))]
  rw [he] at h₁
  linarith only [h₁, h₂]

end JointEntropy.Grid.Ramp
