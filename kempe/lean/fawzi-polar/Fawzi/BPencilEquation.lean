import Fawzi.BPencilRelation
import Fawzi.BPencilHilbert

/-! An unconditional equation for the image, independently of the real boundary.
Homogeneity follows from the exact cone property, not an imposed projective closure. -/

namespace Fawzi.B

open MvPolynomial

theorem relation_components_of_scaling {ι K : Type} [Field K] [Infinite K]
    (P : MvPolynomial ι K) (x : ι → K) (h : ∀ c : K, eval (c • x) P = 0) (n : ℕ) :
    eval x (homogeneousComponent n P) = 0 := by
  have hz : (radialPolynomial P).map (eval x) = 0 := by
    apply Polynomial.funext
    intro c
    have he : (Polynomial.evalRingHom c).comp
        ((Polynomial.mapRingHom (eval x)).comp radialPolynomial) = eval (c • x) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r; simp [radialPolynomial]
      · intro i; simp [radialPolynomial]; exact mul_comm _ _
    rw [Polynomial.eval_zero, ← h c, ← he]
    rfl
  have he := congrArg (fun f : Polynomial K => f.coeff n) hz
  simpa only [Polynomial.coeff_map, radialPolynomial_coeff, Polynomial.coeff_zero] using he

variable {m h : ℕ} {K : Type} [Field K] [IsAlgClosed K]

theorem pencil_relation_component {P : MvPolynomial (Option (PencilIndex m h)) K}
    (hp : aeval (pencilCoordinates K m h) P = 0) (n : ℕ) :
    aeval (pencilCoordinates K m h) (homogeneousComponent n P) = 0 := by
  rw [pencilCoordinates_eq_zero] at hp ⊢
  intro Y hs hr
  apply relation_components_of_scaling
  intro c
  rw [← map_smul]
  refine hp _ (hs.smul c) ?_
  by_cases hc : c = 0
  · simp [hc]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors Y (mem_nonZeroDivisors_of_ne_zero hc)]
  exact hr

theorem pencil_has_homogeneous_relation (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    ∃ P : MvPolynomial (Option (PencilIndex m h)) K, P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧ aeval (pencilCoordinates K m h) P = 0 := by
  have hdep : ¬AlgebraicIndependent K (pencilCoordinates K m h) := by
    intro h
    have hle := h.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_option, coneRing_trdeg K hm h0] at hle
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp hle)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hp, hn⟩ := hdep
  have he : ∃ n, homogeneousComponent n P ≠ 0 := by
    by_contra! h
    exact hn ((sum_homogeneousComponent P).symm.trans (Finset.sum_eq_zero fun i _ => h i))
  obtain ⟨n, h⟩ := he
  have hh := homogeneousComponent_isHomogeneous n P
  refine ⟨_, h, ?_, pencil_relation_component hp n⟩
  rwa [hh.totalDegree h]

theorem pencil_equation (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    ∃ F : MvPolynomial (Option (PencilIndex m h)) K,
      Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q) ∧
      ∃ i, aeval (pencilCoordinates K m h) (pderiv i F) ≠ 0 :=
  pencil_principal_homogeneous_relation K h0 hm (pencil_has_homogeneous_relation K h0 hm)

end Fawzi.B
