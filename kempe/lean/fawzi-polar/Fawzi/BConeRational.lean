import Fawzi.BConeFunctionField

/-! # B: the Schur chart is a rational parametrization of the function field -/

open MvPolynomial
noncomputable section
namespace Fawzi.B

variable {m h : ℕ} {K : Type} [Field K]

theorem fractionRing_of_denominators {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (A : Subalgebra K R)
    (hd : ∀ x : R, ∃ d : R, d ∈ A ∧ d ≠ 0 ∧ d*x ∈ A) :
    IsFractionRing A (FractionRing R) := by
  let f := algebraMap R (FractionRing R)
  have hi : Function.Injective f := IsFractionRing.injective _ _
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective R z
  obtain ⟨a,ha,ha',hax⟩ := hd x
  obtain ⟨b,hb,hb',hby⟩ := hd y
  have he : f (a*b) ≠ 0 := (map_ne_zero_iff f hi).mpr (mul_ne_zero ha' hb')
  refine ⟨⟨b*(a*x),A.mul_mem hb hax⟩,⟨a*(b*y),A.mul_mem ha hby⟩,?_⟩
  change f x / f y = f (b*(a*x)) / f (a*(b*y))
  rw [mul_left_comm b a, ← mul_assoc a b, ← mul_assoc a b, map_mul f (a*b) x,
    map_mul f (a*b) y, mul_div_mul_left _ _ he]

theorem coneRing_schur_denominators [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) (y : ConeRing K (Fin m) (2*h)) :
    let A := Algebra.adjoin K (Set.range (schurCoordinates K m h))
    ∃ d : ConeRing K (Fin m) (2*h), d ∈ A ∧ d ≠ 0 ∧ d*y ∈ A := by
  have := coneRing_domain K m (2*h)
  let A := Algebra.adjoin K (Set.range (schurCoordinates K m h))
  have hmemb (p : MvPolynomial (SchurIndex m h) K) : aeval (schurCoordinates K m h) p ∈ A := by
    rw [show A = _ from Algebra.adjoin_range_eq_range_aeval K (schurCoordinates K m h)]
    exact ⟨p,rfl⟩
  let D := aeval (schurCoordinates K m h) (schurDenominator K hm)
  have hD : D ≠ 0 := by
    intro he
    exact schurDenominator_ne_zero K hm
      (algebraicIndependent_iff.mp (schurCoordinates_independent K hm) _ he)
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K
    (vanishingIdeal K (symmetricRankCone K (Fin m) (2*h))) y
  change ∃ d, d ∈ A ∧ d ≠ 0 ∧ d*coneQuotient K (Fin m) (2*h) p ∈ A
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,A.one_mem, one_ne_zero, ?_⟩
    rw [one_mul]
    have he := hmemb (C c)
    rw [schurCoordinates_aeval, rename_C] at he
    exact he
  | add p q hp hq =>
    obtain ⟨a,ha,ha',hap⟩ := hp
    obtain ⟨b,hb,hb',hbq⟩ := hq
    refine ⟨a*b,A.mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
    rw [map_add, mul_add, mul_assoc, mul_left_comm a b, mul_assoc]
    exact A.add_mem (A.mul_mem hb hap) (A.mul_mem ha hbq)
  | mul_X p i hp =>
    obtain ⟨a,ha,ha',hap⟩ := hp
    refine ⟨a*D,A.mul_mem ha (hmemb _),mul_ne_zero ha' hD,?_⟩
    rw [map_mul, mul_mul_mul_comm]
    apply A.mul_mem hap
    dsimp only [D]
    rw [schurCoordinates_identity hm]
    exact hmemb _

/-- The field is purely transcendental, not just an algebraic extension. -/
theorem coneFunctionField_rational (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (hm : 2*h < m) :
    Nonempty (FractionRing (MvPolynomial (SchurIndex m h) K) ≃ₐ[K]
      FractionRing (ConeRing K (Fin m) (2*h))) := by
  have := coneRing_domain K m (2*h)
  have := fractionRing_of_denominators (Algebra.adjoin K (Set.range (schurCoordinates K m h)))
    (coneRing_schur_denominators hm)
  exact ⟨IsFractionRing.algEquivOfAlgEquiv (schurCoordinates_independent K hm).aevalEquiv⟩

end Fawzi.B
