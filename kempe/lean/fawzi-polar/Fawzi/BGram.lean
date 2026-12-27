import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Matrix LinearMap Module

namespace Fawzi.B

variable {K α : Type*} [Field K] [Fintype α] {q : ℕ}

/-- Keep exactly the nonzero diagonal entries and pad with zero columns. -/
theorem diagonal_gram [DecidableEq α] [IsAlgClosed K] (w : α → K)
    (hr : (diagonal w).rank ≤ q) :
    ∃ U : Matrix α (Fin q) K, U * Uᵀ = diagonal w := by
  classical
  rw [Matrix.rank_diagonal] at hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {i // w i ≠ 0} ≤ Fintype.card (Fin q) by simpa using hr)
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (w i) (show 0 < 2 by decide)
  let U : Matrix α (Fin q) K :=
    Matrix.of fun i j => if hi : w i ≠ 0 then if e ⟨i, hi⟩ = j then z i else 0 else 0
  refine ⟨U, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    by_cases hi : w i ≠ 0
    · rw [Finset.sum_eq_single (e ⟨i, hi⟩)]
      · simp [U, hi, ← pow_two, hz]
      · intro b _ hb
        simp [U, hi, Ne.symm hb]
      · simp
    · simp [U, not_ne_iff.mp hi]
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hi : w i ≠ 0
    · by_cases hj : w j ≠ 0
      · by_cases hb : e ⟨i, hi⟩ = b
        · subst b
          have he : e ⟨j, hj⟩ ≠ e ⟨i, hi⟩ := e.injective.ne (by
            intro h
            exact hij (congrArg Subtype.val h.symm))
          simp [U, hi, hj, he]
        · simp [U, hi, hb]
      · simp [U, hj]
    · simp [U, hi]

/-- Congruence diagonalization of the bilinear form works even for singular
symmetric matrices. Transpose, not conjugate transpose, is essential here. -/
theorem symmetric_gram [IsAlgClosed K] [CharZero K]
    {A : Matrix α α K} (hs : A.IsSymm) (hr : A.rank ≤ q) :
    ∃ U : Matrix α (Fin q) K, U * Uᵀ = A := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := BilinForm.exists_orthogonal_basis
    (BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs))
  let w := fun i => A.toBilin' (b i) (b i)
  have hd : BilinForm.toMatrix b A.toBilin' = diagonal w := by
    ext i j
    rw [BilinForm.toMatrix_apply, diagonal_apply]
    split
    · subst j; rfl
    · exact hb ‹i ≠ j›
  have hforward :=
    BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun K α) b A.toBilin'
  have hbackward :=
    BilinForm.toMatrix_mul_basis_toMatrix b (Pi.basisFun K α) A.toBilin'
  rw [BilinForm.toMatrix_basisFun, BilinForm.toMatrix'_toBilin', hd] at hforward hbackward
  have hrank : (diagonal w).rank ≤ q := by
    rw [← hforward]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  obtain ⟨U, hU⟩ := diagonal_gram w hrank
  refine ⟨(b.toMatrix (Pi.basisFun K α))ᵀ * U, ?_⟩
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc _ U, hU]
  exact hbackward

end Fawzi.B
