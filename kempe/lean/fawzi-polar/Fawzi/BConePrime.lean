import Fawzi.BCone
import Fawzi.BGram
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K α : Type*} [Field K] [Fintype α] {q : ℕ}

/-- Coordinate pullback along U ↦ U Uᵀ. -/
def gramPullback (K α : Type*) [Field K] (q : ℕ) :
    MvPolynomial (α × α) K →ₐ[K] MvPolynomial (α × Fin q) K :=
  bind₁ (fun ij => ∑ k, X (ij.1, k) * X (ij.2, k))

omit [Fintype α] in
theorem eval_gramPullback (x : α × Fin q → K) (P : MvPolynomial (α × α) K) :
    eval x (gramPullback K α q P) =
      eval (fun ij => ∑ k, x (ij.1,k) * x (ij.2,k)) P := by
  unfold gramPullback
  rw [← aeval_eq_eval, aeval_bind₁]
  simp only [map_sum, map_mul, aeval_X, aeval_eq_eval]

theorem gram_mem_symmetricRankCone (U : Matrix α (Fin q) K) :
    (fun ij => (U * Uᵀ) ij.1 ij.2) ∈ symmetricRankCone K α q := by
  change (U * Uᵀ).IsSymm ∧ (U * Uᵀ).rank ≤ q
  constructor
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose]
  · exact (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin _))

theorem vanishingIdeal_symmetricRankCone_eq_ker (K α : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [Fintype α] (q : ℕ) :
    vanishingIdeal K (symmetricRankCone K α q) = RingHom.ker (gramPullback K α q) := by
  ext P
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, eval_gramPullback]
    exact h _ (gram_mem_symmetricRankCone (Matrix.of fun i k => x (i,k)))
  · intro h y hy
    obtain ⟨U, hU⟩ := symmetric_gram hy.1 hy.2
    have he := eval_gramPullback (fun ij => U ij.1 ij.2) P
    rw [h, map_zero] at he
    change 0 = eval (fun ij => (U * Uᵀ) ij.1 ij.2) P at he
    rw [hU] at he
    exact he.symm

theorem vanishingIdeal_symmetricRankCone_isPrime (K α : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [Fintype α] (q : ℕ) :
    (vanishingIdeal K (symmetricRankCone K α q)).IsPrime := by
  rw [vanishingIdeal_symmetricRankCone_eq_ker]
  exact RingHom.ker_isPrime _

end Fawzi.B
