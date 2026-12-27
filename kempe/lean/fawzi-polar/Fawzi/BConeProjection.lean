import Fawzi.BCone
import Fawzi.BKernel
import Fawzi.BProjectionDefs

/-! # B: finite projection for the symmetric rank cone -/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K ι α : Type*} [Field K] [Fintype α]

abbrev ConeRing (K α : Type*) [Field K] [Fintype α] (q : ℕ) :=
  MvPolynomial (α × α) K ⧸ vanishingIdeal K (symmetricRankCone K α q)

abbrev coneQuotient (K α : Type*) [Field K] [Fintype α] (q : ℕ) :
    MvPolynomial (α × α) K →ₐ[K] ConeRing K α q :=
  Ideal.Quotient.mkₐ K (vanishingIdeal K (symmetricRankCone K α q))

def traceForm (A : Matrix α α K) : MvPolynomial (α × α) K :=
  ∑ i, ∑ j, C (A i j) * X (j, i)

theorem traceForm_homogeneous (A : Matrix α α K) : (traceForm A).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X K (j,i)).C_mul _

theorem traceForm_eval (A : Matrix α α K) (x : α × α → K) :
    aeval x (traceForm A) = (A * asMatrix x).trace := by
  simp [traceForm, Matrix.trace, Matrix.mul_apply, asMatrix]

theorem coneQuotient_eq_zero {q : ℕ} {P : MvPolynomial (α × α) K} :
    coneQuotient K α q P = 0 ↔ ∀ x ∈ symmetricRankCone K α q, aeval x P = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem rankCone_of_homogeneous_relations {q : ℕ} {x : α × α → K}
    (he : ∀ p : MvPolynomial (α × α) K, coneQuotient K α q p = 0 →
      (∃ n, p.IsHomogeneous n) → aeval x p = 0) :
    x ∈ symmetricRankCone K α q := by
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    have h : coneQuotient K α q (X (j,i) - X (i,j)) = 0 := by
      apply coneQuotient_eq_zero.mpr
      intro y hy
      rw [map_sub, aeval_X, aeval_X]
      exact sub_eq_zero.mpr (hy.1.apply i j)
    have hs := he _ h ⟨1, (isHomogeneous_X K _).sub (isHomogeneous_X K _)⟩
    rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at hs
    exact hs
  · by_contra! h
    obtain ⟨L, U, hLU⟩ := rank_compression (asMatrix x)
    have hdet := he _ (coneQuotient_eq_zero.mpr (compressionDet_vanishes L U h))
      ⟨_, compressionDet_homogeneous L U⟩
    rw [compressionDet_eval, hLU, Matrix.det_one] at hdet
    exact one_ne_zero hdet

/-- Coordinate functions of the image, as elements of the source coordinate ring. -/
def traceCoordinates (q : ℕ) (A : ι → Matrix α α K) : ι → ConeRing K α q :=
  coneQuotient K α q ∘ (traceForm ∘ A)

theorem cone_center_zero {q : ℕ} (A : ι → Matrix α α K)
    (hker : ∀ Y : Matrix α α K, Y.IsSymm → Y.rank ≤ q →
      (∀ i, (A i * Y).trace = 0) → Y = 0)
    (x : α × α → K)
    (hx : ∀ p ∈ centerSystem (coneQuotient K α q) (traceForm ∘ A), aeval x p = 0) :
    x = 0 := by
  have he : x ∈ symmetricRankCone K α q :=
    rankCone_of_homogeneous_relations (fun p hp hd => hx p (Or.inl ⟨hp, hd⟩))
  have hy : asMatrix x = 0 := by
    refine hker _ he.1 he.2 ?_
    intro i
    rw [← traceForm_eval]
    exact hx _ (Or.inr (Set.mem_range_self i))
  funext p
  exact congrArg (fun Y : Matrix α α K => Y p.1 p.2) hy

theorem rankCone_projection_finite [IsAlgClosed K] {q : ℕ} (A : ι → Matrix α α K)
    (hker : ∀ Y : Matrix α α K, Y.IsSymm → Y.rank ≤ q →
      (∀ i, (A i * Y).trace = 0) → Y = 0) :
    Module.Finite ↥(Algebra.adjoin K (Set.range (traceCoordinates q A))) (ConeRing K α q) :=
  projection_finite (coneQuotient K α q) (Ideal.Quotient.mkₐ_surjective K _)
    (traceForm ∘ A) (fun i => traceForm_homogeneous (A i)) (cone_center_zero A hker)

end Fawzi.B
