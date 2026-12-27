import Fawzi.BConeRational
import Fawzi.BBirational

/-! # B: the rational inverse identifies the function fields

Use only the nonempty open in HasPencilInverse. Clearing denominators gives
identities in the coordinate ring; the induced field isomorphism agrees with
the original projection on image coordinates.
-/

open MvPolynomial
noncomputable section
namespace Fawzi.B

variable {m h : ℕ} {K : Type} [Field K]

abbrev pencilImageRing (K : Type) [Field K] (m h : ℕ) :=
  Algebra.adjoin K (Set.range (pencilCoordinates K m h))

theorem pencil_inverse_denominator (hinv : HasPencilInverse K m h) :
    ∃ d : ConeRing K (Fin m) (2*h), d ∈ pencilImageRing K m h ∧ d ≠ 0 ∧
      ∀ ij, d * coneQuotient K (Fin m) (2*h) (X ij) ∈ pencilImageRing K m h := by
  obtain ⟨_,D,Q,_,_,hne,hdense,hrec⟩ := hinv
  have hmem (P : MvPolynomial (Option (PencilIndex m h)) K) :
      aeval (pencilCoordinates K m h) P ∈ pencilImageRing K m h := by
    rw [pencilImageRing, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P,rfl⟩
  refine ⟨_,hmem D,hne,?_⟩
  rintro ⟨i,j⟩
  have hid : aeval (pencilCoordinates K m h) (Q i j) =
      aeval (pencilCoordinates K m h) D * coneQuotient K (Fin m) (2*h) (X (i,j)) := by
    rw [pencilCoordinates_eval, pencilCoordinates_eval, ← map_mul, ← sub_eq_zero, ← map_sub,
      coneQuotient_eq_zero]
    intro x hx
    refine hdense _ ?_ (asMatrix x) hx.1 hx.2
    intro Y hs hr hn
    have he := (div_eq_iff hn).mp ((hrec Y hs hr hn).1 i j)
    rw [← aeval_eq_eval, map_sub, map_mul, aeval_X, pencilForms_eval, pencilForms_eval]
    exact sub_eq_zero.mpr (he.trans (mul_comm _ _))
  rw [← hid]
  exact hmem _

theorem pencil_inverse_fraction_ring [IsAlgClosed K] [CharZero K]
    (hinv : HasPencilInverse K m h) :
    IsFractionRing (pencilImageRing K m h) (FractionRing (ConeRing K (Fin m) (2*h))) := by
  have := coneRing_domain K m (2*h)
  let A := pencilImageRing K m h
  obtain ⟨D,hD,hd,hvar⟩ := pencil_inverse_denominator hinv
  apply fractionRing_of_denominators A
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K
    (vanishingIdeal K (symmetricRankCone K (Fin m) (2*h))) x
  change ∃ d, d ∈ A ∧ d ≠ 0 ∧ d*coneQuotient K (Fin m) (2*h) p ∈ A
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,A.one_mem,one_ne_zero,?_⟩
    rw [one_mul]
    exact A.algebraMap_mem c
  | add p q hp hq =>
    obtain ⟨a,ha,ha',hap⟩ := hp
    obtain ⟨b,hb,hb',hbq⟩ := hq
    refine ⟨a*b,A.mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
    rw [map_add, mul_add, mul_assoc, mul_left_comm a b, mul_assoc]
    exact A.add_mem (A.mul_mem hb hap) (A.mul_mem ha hbq)
  | mul_X p i hp =>
    obtain ⟨a,ha,ha',hap⟩ := hp
    refine ⟨a*D,A.mul_mem ha hD,mul_ne_zero ha' hd,?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact A.mul_mem hap (hvar i)

theorem pencil_functionField_of_inverse [IsAlgClosed K] [CharZero K] (hinv : HasPencilInverse K m h) :
    ∃ e : FractionRing (pencilImageRing K m h) ≃ₐ[K]
        FractionRing (ConeRing K (Fin m) (2*h)),
      ∀ x : pencilImageRing K m h, e (algebraMap (pencilImageRing K m h) _ x) =
        algebraMap (ConeRing K (Fin m) (2*h)) _ x.val := by
  have := coneRing_domain K m (2*h)
  have := pencil_inverse_fraction_ring hinv
  refine ⟨IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.refl : pencilImageRing K m h ≃ₐ[K] _), ?_⟩
  intro x
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl

/-- The actual complex projection induces this isomorphism. -/
theorem pencil_functionField (h0 : 0 < h) (hm : 2*h < m) :
    ∃ e : FractionRing (pencilImageRing ℂ m h) ≃ₐ[ℂ]
        FractionRing (ConeRing ℂ (Fin m) (2*h)),
      ∀ x : pencilImageRing ℂ m h, e (algebraMap (pencilImageRing ℂ m h) _ x) =
        algebraMap (ConeRing ℂ (Fin m) (2*h)) _ x.val :=
  pencil_functionField_of_inverse (pencil_birational h0 hm)

theorem pencil_functionField_rational (h0 : 0 < h) (hm : 2*h < m) :
    Nonempty (FractionRing (MvPolynomial (SchurIndex m h) ℂ) ≃ₐ[ℂ]
      FractionRing (pencilImageRing ℂ m h)) := by
  obtain ⟨f⟩ := coneFunctionField_rational ℂ hm
  obtain ⟨g,_⟩ := pencil_functionField h0 hm
  exact ⟨f.trans g.symm⟩

end Fawzi.B
