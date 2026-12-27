import Fawzi.BProjectionDefs
import Fawzi.BCone
import Mathlib.Basic.Complex.BigOperators

/-! # B. Complexification of the real pencil and rank preservation -/

namespace Fawzi.B

open Matrix
variable {m h : ℕ}

theorem coefficientMatrix_map_complex (i : Option (PencilIndex m h)) :
    (coefficientMatrix ℝ i).map Complex.ofReal = coefficientMatrix ℂ i := by
  ext a b
  rw [Matrix.map_apply]
  rcases i with _ | i
  · rw [coefficientMatrix, coefficientMatrix, ← constantMatrix_integer ℝ,
      ← constantMatrix_integer ℂ, Complex.ofReal_intCast]
  · rw [coefficientMatrix, coefficientMatrix, ← directionMatrix_integer ℝ,
      ← directionMatrix_integer ℂ, Complex.ofReal_intCast]

theorem projection_map_complex (h : ℕ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    projection ℂ m h (Y.map Complex.ofReal) = Complex.ofReal ∘ projection ℝ m h Y := by
  funext i
  rw [Function.comp_apply, projection_apply, projection_apply,
    ← coefficientMatrix_map_complex i]
  simp [Matrix.trace, Matrix.mul_apply, Complex.ofReal_sum]

theorem rank_factorization {K : Type*} [Field K] (Y : Matrix (Fin m) (Fin m) K) :
    ∃ (U : Matrix (Fin m) (Fin Y.rank) K) (V : Matrix (Fin Y.rank) (Fin m) K), U * V = Y := by
  let f := Y.mulVecLin
  let e : f.range ≃ₗ[K] (Fin Y.rank → K) := (Module.finBasis K f.range).equivFun
  refine ⟨LinearMap.toMatrix' (f.range.subtype.comp e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap.comp f.rangeRestrict), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    Matrix.toLin'_apply']
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem rank_map_complex (Y : Matrix (Fin m) (Fin m) ℝ) :
    (Y.map Complex.ofReal).rank = Y.rank := by
  change (Y.map Complex.ofRealHom).rank = Y.rank
  apply le_antisymm
  · obtain ⟨U,V,hUV⟩ := rank_factorization Y
    have he := congrArg (fun A => Matrix.map A Complex.ofRealHom) hUV
    rw [Matrix.map_mul] at he
    rw [← he]
    exact (rank_mul_le_left _ _).trans
      ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
  · obtain ⟨L,U,hLU⟩ := rank_compression Y
    have he := congrArg (fun A => Matrix.map A Complex.ofRealHom) hLU
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one] at he <;> simp
    have hl := (rank_mul_le_left _ (U.map Complex.ofRealHom)).trans
      (rank_mul_le_right (L.map Complex.ofRealHom) (Y.map Complex.ofRealHom))
    rwa [he, Matrix.rank_one, Fintype.card_fin] at hl

end Fawzi.B
