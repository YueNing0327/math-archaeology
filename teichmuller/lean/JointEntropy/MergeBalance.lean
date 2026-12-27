import JointEntropy.MergeDefs

/-! Algebra of the merged row. Do not assume that the lateral
charges C or their upper bounds M have either sign. The only comparisons
below are made against their common ceiling N. -/
namespace JointEntropy.Grid

variable {d : ℕ}

theorem merge_balance {G G' t θ N V U : ℝ} {q q' C M : Fin d → ℝ}
    (ht : 0 ≤ t) (hq : ∀ j, 0 ≤ q' j) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (he : G'-G = 2*t + ∑ j, (q j - q' j)) (hg : (1-θ)*G' ≤ G)
    (hd : ∀ j, q' j ≤ q j) (hv : V ≤ N) (hu : U ≤ N)
    (hc : ∀ j, C j ≤ M j) (hm : ∀ j, M j ≤ N) :
    G*V + 2*t*U + (∑ j, q j*C j) ≤
      (1-θ)*(G'*V + ∑ j, q' j*C j) + θ*(G'*N + ∑ j, q' j*M j) := by
  have hV := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hv)
  have hU := mul_nonneg ht (sub_nonneg.mpr hu)
  have hrow (j : Fin d) :
      q j*C j ≤ (1-θ)*(q' j*C j) + θ*(q' j*M j) + (q j-q' j)*N := by
    have h₁ := mul_nonneg (sub_nonneg.mpr (hd j))
      (sub_nonneg.mpr ((hc j).trans (hm j)))
    have h₂ := mul_nonneg (mul_nonneg hθ.1 (hq j)) (sub_nonneg.mpr (hc j))
    linarith only [h₁, h₂]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrow j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  linarith only [hV, hU, hsum, congrArg (fun x => x*N) he]

end JointEntropy.Grid
