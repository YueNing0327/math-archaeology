import Fawzi.BPencilEquation
import Fawzi.BBoundaryRelation

/-! The principal complex image equation may be chosen with real coefficients.
The proof uses only the real Gram family, not invariance of an unspecified slice. -/

open MvPolynomial Matrix ComplexConjugate

namespace Fawzi.B

variable {m h : ℕ}

/-- The relation ideal is fixed by coefficient conjugation. -/
theorem pencil_conjugate_relation {P : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hp : aeval (pencilCoordinates ℂ m h) P = 0) :
    aeval (pencilCoordinates ℂ m h) (MvPolynomial.map (starRingEnd ℂ) P) = 0 := by
  refine relation_of_real_patch (0 : Matrix (Fin m) (Fin (2*h)) ℝ) ?_
  apply Filter.Eventually.of_forall
  intro U
  have hs : (U * Uᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  have hr : (U * Uᵀ).rank ≤ 2*h :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
  have h := (pencilCoordinates_eq_zero _).mp hp ((U * Uᵀ).map Complex.ofReal)
    (hs.map _) (by rwa [rank_map_complex])
  rw [projection_map_complex] at h
  have he := congrArg (starRingEnd ℂ) h
  rw [map_eval, map_zero] at he
  simpa only [Function.comp_def, Complex.conj_ofReal] using he

theorem real_coefficients_of_normalized {ι : Type} {P : MvPolynomial ι ℂ}
    (hh : P.IsHomogeneous P.totalDegree) (hd : P ∣ MvPolynomial.map (starRingEnd ℂ) P)
    (d : ι →₀ ℕ) (hn : P.coeff d = 1) :
    ∃ Q : MvPolynomial ι ℝ, MvPolynomial.map Complex.ofRealHom Q = P := by
  have hp : P ≠ 0 := fun h => by simp [h] at hn
  have hm : MvPolynomial.map (starRingEnd ℂ) P ≠ 0 := by
    intro he
    have h := congrArg (fun f : MvPolynomial ι ℂ => f.coeff d) he
    simp [coeff_map, hn] at h
  obtain ⟨G, hG⟩ := hd
  have hg : G ≠ 0 := fun h => hm (by rw [hG, h, mul_zero])
  have hf := (hh.map (starRingEnd ℂ)).totalDegree hm
  rw [hG, totalDegree_mul_of_isDomain hp hg] at hf
  have hconst : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [hconst, mul_comm P] at hG
  have hc := congrArg (fun f : MvPolynomial ι ℂ => f.coeff d) hG
  simp only [coeff_map, coeff_C_mul, hn, map_one, mul_one] at hc
  rw [← hc, map_one, one_mul] at hG
  refine ⟨∑ e ∈ P.support, monomial e (P.coeff e).re, ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ P.as_sum.symm
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_monomial]
  have hc' : conj (P.coeff e) = P.coeff e := by
    rw [← coeff_map, hG]
  rw [Complex.ofRealHom_eq_coe, Complex.conj_eq_iff_re.mp hc']

set_option maxHeartbeats 500000 in
theorem pencil_real_equation (h0 : 0 < h) (hm : 2*h < m) :
    ∃ F : MvPolynomial (Option (PencilIndex m h)) ℂ,
      Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) ∧
      (∃ i, aeval (pencilCoordinates ℂ m h) (pderiv i F) ≠ 0) ∧
      ∃ P : MvPolynomial (Option (PencilIndex m h)) ℝ, MvPolynomial.map Complex.ofRealHom P = F := by
  have := coneRing_domain ℂ m (2*h)
  obtain ⟨G, hi, hh, hgen, _⟩ := pencil_equation ℂ h0 hm
  obtain ⟨d, hd⟩ := (support_nonempty.mpr hi.ne_zero)
  have hn := mem_support_iff.mp hd
  let F := C (G.coeff d)⁻¹ * G
  have hu : IsUnit (C (G.coeff d)⁻¹ : MvPolynomial (Option (PencilIndex m h)) ℂ) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map _
  have hfi : Irreducible F := (irreducible_isUnit_mul hu).mpr hi
  have hf : F.IsHomogeneous F.totalDegree := by
    have hh' : F.IsHomogeneous G.totalDegree := hh.C_mul _
    rwa [hh'.totalDegree hfi.ne_zero]
  have hfg : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q :=
    fun Q => (hgen Q).trans hu.mul_left_dvd.symm
  refine ⟨F, hfi, hf, hfg, nonzero_generic_partial _ hfi.ne_zero hf hfg, ?_⟩
  exact real_coefficients_of_normalized hf
    ((hfg _).mp (pencil_conjugate_relation ((hfg F).mpr (dvd_refl _)))) d
    ((coeff_C_mul _ _ _).trans (inv_mul_cancel₀ hn))

end Fawzi.B
