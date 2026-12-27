import Fawzi.BSchurChart
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # B: the transcendence degree of the cone and its function field -/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {m h r : ℕ} {K : Type} [Field K]

/-- The free entries of the exterior Schur chart in the coordinate ring. -/
def schurCoordinates (K : Type) [Field K] (m h : ℕ) :
    SchurIndex m h → ConeRing K (Fin m) (2*h) :=
  fun ij => coneQuotient K (Fin m) (2*h) (X ij.val)

theorem schurCoordinates_aeval (p : MvPolynomial (SchurIndex m h) K) :
    aeval (schurCoordinates K m h) p =
      coneQuotient K (Fin m) (2*h) (rename Subtype.val p) := by
  have he : aeval (schurCoordinates K m h) =
      (coneQuotient K (Fin m) (2*h)).comp (rename Subtype.val) := by
    ext ij
    simp [schurCoordinates]
  rw [he]
  rfl

/-- There is no relation on the retained entries: multiply a putative
relation by det P to include the parameters where the chart is undefined. -/
theorem schurCoordinates_independent (K : Type) [Field K] [Infinite K] (hm : 2*h < m) :
    AlgebraicIndependent K (schurCoordinates K m h) := by
  rw [algebraicIndependent_iff]
  intro p hp
  rw [schurCoordinates_aeval, coneQuotient_eq_zero] at hp
  suffices he : schurDenominator K hm * p = 0 from
    (mul_eq_zero.mp he).resolve_left (schurDenominator_ne_zero K hm)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero, ← aeval_eq_eval, schurDenominator_eval]
  by_cases hd : (schurBlock hm x).det = 0
  · rw [hd, zero_mul]
  obtain ⟨y,hy,hx⟩ := schur_completion hm x hd
  have he := hp y hy
  rw [aeval_rename, hx] at he
  rw [he, mul_zero]

/-- Every cone entry is rational in the free entries with the *same*
denominator. This identity belongs to the coordinate ring, not merely
to a specialization at an invertible principal block. -/
theorem schurCoordinates_identity [IsAlgClosed K] [CharZero K] (hm : 2*h < m)
    (ij : Fin m × Fin m) :
    aeval (schurCoordinates K m h) (schurDenominator K hm) *
      coneQuotient K (Fin m) (2*h) (X ij) =
    aeval (schurCoordinates K m h) (schurNumerator K hm ij.1 ij.2) := by
  rw [schurCoordinates_aeval, schurCoordinates_aeval, ← map_mul, ← sub_eq_zero,
    ← map_sub, coneQuotient_eq_zero]
  intro y hy
  rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, schurDenominator_eval, sub_eq_zero]
  let x := y ∘ (Subtype.val : SchurIndex m h → _)
  have he := (schur_adjugate_identity hm y hy).trans (schurNumerator_eval hm x).symm
  exact congrFun (congrFun he ij.1) ij.2

theorem coneRing_domain (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (m q : ℕ) : IsDomain (ConeRing K (Fin m) q) := by
  have := vanishingIdeal_symmetricRankCone_isPrime K (Fin m) q
  exact Ideal.Quotient.isDomain _

theorem coneRing_algebraic_schurCoordinates (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range (schurCoordinates K m h))) (ConeRing K (Fin m) (2*h)) := by
  have := coneRing_domain K m (2*h)
  let A := Algebra.adjoin K (Set.range (schurCoordinates K m h))
  let D := aeval (schurCoordinates K m h) (schurDenominator K hm)
  have hD : D ≠ 0 := by
    intro he
    exact schurDenominator_ne_zero K hm
      (algebraicIndependent_iff.mp (schurCoordinates_independent K hm) _ he)
  have hmem (p : MvPolynomial (SchurIndex m h) K) :
      IsAlgebraic A (aeval (schurCoordinates K m h) p) := by
    have he : aeval (schurCoordinates K m h) p ∈ A := by
      rw [show A = _ from Algebra.adjoin_range_eq_range_aeval K (schurCoordinates K m h)]
      exact ⟨p,rfl⟩
    exact isAlgebraic_algebraMap (A := ConeRing K (Fin m) (2*h)) (⟨_,he⟩ : A)
  have hvar (ij : Fin m × Fin m) :
      IsAlgebraic A (coneQuotient K (Fin m) (2*h) (X ij)) := by
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hD)
      (hmem (schurDenominator K hm)) ?_
    dsimp only [D]
    rw [schurCoordinates_identity hm]
    exact hmem _
  constructor
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K
    (vanishingIdeal K (symmetricRankCone K (Fin m) (2*h))) y
  change IsAlgebraic A (coneQuotient K (Fin m) (2*h) p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : coneQuotient K (Fin m) (2*h) (C c) =
        aeval (schurCoordinates K m h) (C c) := by
      rw [schurCoordinates_aeval, rename_C]
    rw [he]
    exact hmem _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p n hp => rw [map_mul]; exact hp.mul (hvar n)

theorem schurCoordinates_transcendenceBasis (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) : IsTranscendenceBasis K (schurCoordinates K m h) := by
  have := coneRing_domain K m (2*h)
  have := coneRing_algebraic_schurCoordinates K hm
  exact (schurCoordinates_independent K hm).isTranscendenceBasis_of_trdeg_le_of_finite
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range (schurCoordinates K m h))).trans Cardinal.mk_range_le)

theorem coneRing_trdeg (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) (hh : 0 < h) :
    Algebra.trdeg K (ConeRing K (Fin m) (2*h)) =
      (Fintype.card (PencilIndex m h) : Cardinal) := by
  have := coneRing_domain K m (2*h)
  rw [← (schurCoordinates_transcendenceBasis K hm).cardinalMk_eq_trdeg, Cardinal.mk_fintype,
    pencilIndex_card_exterior m h hh (by omega)]

end Fawzi.B
