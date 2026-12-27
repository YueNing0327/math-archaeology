import Fawzi.BPrincipal
import Fawzi.BFinitePencil
import Fawzi.BConeTrdeg

/-! A principal irreducible equation for the specific pencil projection. -/

open MvPolynomial

namespace Fawzi.B

variable {ι R A : Type} [Fintype ι] [Field R] [CommRing A] [IsDomain A] [Algebra R A]

/-- Finite over n+1 prescribed coordinates and of transcendence degree n:
a transcendence basis is obtained by deleting exactly one of them. -/
theorem independent_after_deleting (v : Option ι → A)
    (hfin : Module.Finite ↥(Algebra.adjoin R (Set.range v)) A)
    (hdim : Algebra.trdeg R A = (Fintype.card ι : Cardinal)) :
    ∃ j : Option ι, AlgebraicIndependent R (fun i : {i // i ≠ j} => v i.val) := by
  classical
  have : Algebra.IsIntegral ↥(Algebra.adjoin R (Set.range v)) A := .of_finite _ _
  have : Algebra.IsAlgebraic ↥(Algebra.adjoin R (Set.range v)) A := Algebra.IsIntegral.isAlgebraic
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := R) (Set.range v)
  let w : t → Option ι := Set.rangeSplitting v ∘ Set.inclusion ht
  have hw (a : t) : v (w a) = a.val := Set.apply_rangeSplitting v _
  have hinj : Function.Injective w :=
    fun a b he => Subtype.ext ((hw a).symm.trans ((congrArg v he).trans (hw b)))
  let : Fintype t := Fintype.ofInjective w hinj
  have hcard : Fintype.card t = Fintype.card ι := by
    have hc := hb.cardinalMk_eq_trdeg.trans hdim
    rw [Cardinal.mk_fintype] at hc
    exact Nat.cast_injective hc
  have hns : ¬Function.Surjective w := by
    intro hs
    have hc := Fintype.card_le_of_surjective w hs
    rw [Fintype.card_option, hcard] at hc
    exact Nat.not_succ_le_self _ hc
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨j, hj⟩ := hns
  let u : t → {i // i ≠ j} := fun a => ⟨w a, hj a⟩
  have hu : Function.Bijective u := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => hinj
      (congrArg Subtype.val h), ?_⟩
    have h := Fintype.card_congr (Equiv.optionSubtypeNe j)
    rw [Fintype.card_option, Fintype.card_option] at h
    exact hcard.trans (Nat.succ.inj h).symm
  refine ⟨j, (algebraicIndependent_equiv (Equiv.ofBijective u hu)).mp ?_⟩
  have he : (fun i : {i // i ≠ j} => v i.val) ∘ Equiv.ofBijective u hu =
      (Subtype.val : t → A) := funext hw
  rw [he]
  exact hb.1


variable {m h : ℕ}

theorem pencil_independent_after_deleting (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    ∃ j : Option (PencilIndex m h), AlgebraicIndependent K
      (fun i : {i // i ≠ j} => pencilCoordinates K m h i.val) := by
  have := coneRing_domain K m (2*h)
  exact independent_after_deleting _ (pencil_projection_finite K h0 hm) (coneRing_trdeg K hm h0)

theorem pencil_principal_homogeneous_relation (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m)
    (hrel : ∃ P : MvPolynomial (Option (PencilIndex m h)) K, P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧ aeval (pencilCoordinates K m h) P = 0) :
    ∃ F : MvPolynomial (Option (PencilIndex m h)) K,
      Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q) ∧
      ∃ i, aeval (pencilCoordinates K m h) (pderiv i F) ≠ 0 := by
  have := coneRing_domain K m (2*h)
  obtain ⟨j, hind⟩ := pencil_independent_after_deleting K h0 hm
  exact principal_homogeneous_relation _ j hind hrel

end Fawzi.B
