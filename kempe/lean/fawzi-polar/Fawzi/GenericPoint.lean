import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Basic.Real.Basic

/-! Generic points with derivations. No regularity is assumed for auxiliary functions.

A prime avoiding every nonzero coordinate polynomial gives the generic point.
To extend partial derivatives, complete the independent coordinates to a transcendence
basis. The extension from the polynomial ring to the field is formally étale: it
factors through localization followed by a separable algebraic extension. Use the
base-change isomorphism for differentials to extend the polynomial derivation.
-/

open MvPolynomial KaehlerDifferential

namespace Fawzi

variable {ι K R : Type} [Field R] [Field K] [Algebra R K]

theorem extend_derivation_etale {S : Type} [CommRing S] [Algebra R S] [Algebra S K]
    [IsScalarTower R S K] [Algebra.FormallyEtale S K] (d : Derivation R S K) :
    ∃ δ : Derivation R K K, ∀ s, δ (algebraMap S K s) = d s := by
  let l := d.liftKaehlerDifferential.liftBaseChange K
  let e := (tensorKaehlerEquivOfFormallyEtale R S K).symm
  refine ⟨(l.comp e.toLinearMap).compDer (D R K), fun s => ?_⟩
  change l (e (D R K (algebraMap S K s))) = d s
  rw [show e (D R K (algebraMap S K s)) = _ from
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R S K s]
  exact (LinearMap.liftBaseChange_tmul K d.liftKaehlerDifferential 1 (D R S s)).trans
    ((one_smul K _).trans (d.liftKaehlerDifferential_comp_D s))

variable [CharZero R]

theorem derivation_of_basis {x : ι → K} (hx : IsTranscendenceBasis R x) (v : ι → K) :
    ∃ δ : Derivation R K K, ∀ i, δ (x i) = v i := by
  let P := MvPolynomial ι R
  let L := IntermediateField.adjoin R (Set.range x)
  let y : ι → L := fun i => ⟨x i, IntermediateField.subset_adjoin R _ ⟨i,rfl⟩⟩
  let : Algebra P L := (aeval (R := R) y).toRingHom.toAlgebra
  let : Algebra P K := (aeval (R := R) x).toRingHom.toAlgebra
  have he (p : P) : algebraMap P K p = algebraMap L K (algebraMap P L p) := by
    change aeval x p = L.val (aeval y p)
    rw [comp_aeval_apply]
    rfl
  have : IsScalarTower P L K := .of_algebraMap_eq he
  have : IsScalarTower R P K :=
    .of_algebraMap_eq fun r => ((aeval (R := R) x).commutes r).symm
  have : FaithfulSMul P L := by
    apply (faithfulSMul_iff_algebraMap_injective P L).mpr
    intro p q e
    apply algebraicIndependent_iff_injective_aeval.mp hx.1
    change algebraMap P K p = algebraMap P K q
    rw [he, he, e]
  have : IsFractionRing P L := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_range_iff R x z.val).mp z.property
    refine ⟨p, q, (algebraMap L K).injective ?_⟩
    rw [map_div₀, ← he, ← he]
    exact h
  have : Algebra.FormallyEtale P L := .of_isLocalization (nonZeroDivisors P)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap R L).injective
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.FormallyEtale L K := .of_isSeparable _ _
  have : Algebra.FormallyEtale P K := .comp _ L _
  obtain ⟨δ, hδ⟩ := extend_derivation_etale (MvPolynomial.mkDerivation R v)
  refine ⟨δ, fun i => ?_⟩
  have hi : algebraMap P K (X i) = x i := aeval_X x i
  rw [← hi, hδ, mkDerivation_X]

theorem derivation_of_independent [DecidableEq ι] {x : ι → K} (hx : AlgebraicIndependent R x)
    (j : ι) : ∃ δ : Derivation R K K, ∀ i, δ (x i) = if i = j then 1 else 0 := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := R) (s := Set.range x) hx.coe_range
  obtain ⟨δ, hδ⟩ := derivation_of_basis hb (fun t => if t.val = x j then 1 else 0)
  refine ⟨δ, fun i => ?_⟩
  simpa only [hx.injective.eq_iff] using hδ ⟨x i, hs ⟨i,rfl⟩⟩


/-- A Zariski-dense family of coordinates remains independent at a point of a field,
while every identity of the entire ambient algebra is preserved. -/
theorem independent_in_field {ι A R : Type} [Field R] [CommRing A] [Algebra R A]
    {c : ι → A} (hc : AlgebraicIndependent R c) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R K) (φ : A →ₐ[R] K),
      AlgebraicIndependent R (φ ∘ c) := by
  let S := (nonZeroDivisors (MvPolynomial ι R)).map (aeval (R := R) c)
  have hS : Disjoint ((⊥ : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p, hp, rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) (hc.eq_zero_of_aeval_eq_zero p
      (Ideal.mem_bot.mp h))
  obtain ⟨I, hI, _, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS
  let K := FractionRing (A ⧸ I)
  let φ := (IsScalarTower.toAlgHom R (A ⧸ I) K).comp (Ideal.Quotient.mkₐ R I)
  refine ⟨K, inferInstance, inferInstance, φ, algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  by_contra h
  apply Set.disjoint_left.mp hd _ (show aeval c p ∈ S from
    ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr h, rfl⟩)
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply IsFractionRing.injective (A ⧸ I) K
  rw [map_zero]
  change φ (aeval c p) = 0
  rw [comp_aeval_apply]
  exact hp

/-- Partial derivatives at the same generic point. In particular, arbitrary auxiliary
functions on T can be differentiated after passing to the field K. -/
theorem exists_generic_derivations {ι T : Type} [DecidableEq ι]
    (c : ι → T → ℝ) (hc : AlgebraicIndependent ℝ c) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (φ : (T → ℝ) →ₐ[ℝ] K),
      ∀ j, ∃ δ : Derivation ℝ K K, ∀ i, δ (φ (c i)) = if i = j then 1 else 0 := by
  obtain ⟨K, k, a, φ, hφ⟩ := independent_in_field hc
  exact ⟨K, k, a, φ, derivation_of_independent hφ⟩

end Fawzi
