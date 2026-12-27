import Fawzi.BFinite
import Fawzi.BCramer
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # B: the coordinate ring of the symmetric rank cone

Use all matrix coordinates and impose symmetry by equations. A rank witness
is a compression to an identity matrix by constant rectangular matrices.
Thus rank is detected by homogeneous equations even without a chosen chart.
-/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K ι α : Type*} [Field K] [Fintype α]

theorem rank_compression (Y : Matrix α α K) :
    ∃ (L : Matrix (Fin Y.rank) α K) (U : Matrix α (Fin Y.rank) K), L * Y * U = 1 := by
  classical
  let f := Y.mulVecLin
  let e : f.range ≃ₗ[K] (Fin Y.rank → K) := (Module.finBasis K f.range).equivFun
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨k, hk⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (e.toLinearMap.comp k),
    LinearMap.toMatrix' (g.comp e.symm.toLinearMap), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one,
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
  have hf : Y.mulVecLin = f.range.subtype.comp f.rangeRestrict := rfl
  rw [hf]
  apply LinearMap.ext
  intro v
  have h₁ : f.rangeRestrict (g (e.symm v)) = e.symm v :=
    DFunLike.congr_fun hg (e.symm v)
  have h₂ : k (f.range.subtype (e.symm v)) = e.symm v :=
    DFunLike.congr_fun hk (e.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h₁, h₂,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply]

def asMatrix (x : α × α → K) : Matrix α α K := Matrix.of (fun i j => x (i,j))

def symmetricRankCone (K α : Type*) [Field K] [Fintype α] (q : ℕ) : Set (α × α → K) :=
  {x | (asMatrix x).IsSymm ∧ (asMatrix x).rank ≤ q}

/-- The compression polynomial specializes to the numerical determinant. -/
def compressionDet {d : ℕ} (L : Matrix (Fin d) α K) (U : Matrix α (Fin d) K) :
    MvPolynomial (α × α) K :=
  let V : Matrix α α (MvPolynomial (α × α) K) := Matrix.of fun i j => X (i,j)
  (L.map C * V * U.map C).det

theorem compressionDet_homogeneous {d : ℕ} (L : Matrix (Fin d) α K)
    (U : Matrix α (Fin d) K) : (compressionDet L U).IsHomogeneous d := by
  let V : Matrix α α (MvPolynomial (α × α) K) := Matrix.of fun i j => X (i,j)
  let T : Matrix (Fin d) (Fin d) (MvPolynomial (α × α) K) := L.map C * V * U.map C
  have h (i j : Fin d) : (T i j).IsHomogeneous 1 := by
    unfold T
    rw [Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro l _
    rw [mul_comm, Matrix.mul_apply, Matrix.map_apply]
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro a _
    exact (isHomogeneous_X K (a,l)).C_mul _
  simpa [compressionDet, T, V] using det_homogeneous T (fun _ => 1) h

theorem compressionDet_eval {d : ℕ} (L : Matrix (Fin d) α K)
    (U : Matrix α (Fin d) K) (x : α × α → K) :
    aeval x (compressionDet L U) = (L * asMatrix x * U).det := by
  change eval x (compressionDet L U) = _
  let V : Matrix α α (MvPolynomial (α × α) K) := Matrix.of fun i j => X (i,j)
  have he : V.map (eval x) = asMatrix x := by ext; simp [V, asMatrix]
  change eval x (L.map C * V * U.map C).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, he]
  simp [Matrix.map_map, Function.comp_def]

theorem compressionDet_vanishes {d q : ℕ} (L : Matrix (Fin d) α K)
    (U : Matrix α (Fin d) K) (hd : q < d) :
    compressionDet L U ∈ vanishingIdeal K (symmetricRankCone K α q) := by
  intro x hx
  rw [compressionDet_eval]
  by_contra hne
  have h := ((L * asMatrix x).rank_mul_le_left U).trans
    ((L.rank_mul_le_right (asMatrix x)).trans hx.2)
  rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at h
  exact hd.not_ge h

end Fawzi.B
