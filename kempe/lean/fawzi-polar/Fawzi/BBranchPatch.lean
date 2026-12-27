import Fawzi.BPencilBranch

/-! The affine image of a genuine real open parameter patch is Zariski dense
in the stated branch. The assertion does not concern all real PSD matrices. -/

noncomputable section
open Matrix MvPolynomial Filter Topology
namespace Fawzi.B

theorem signedChart_real {ι : Type} (P : MvPolynomial (Option ι) ℝ) :
    ∃ Q : MvPolynomial ι ℝ,
      MvPolynomial.map Complex.ofRealHom Q = signedChart (MvPolynomial.map Complex.ofRealHom P) := by
  let g : MvPolynomial (Option ι) ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
    aeval fun j => j.elim 1 (fun i => -X i)
  refine ⟨g P, ?_⟩
  induction P using MvPolynomial.induction_on with
  | C a => simp [g, signedChart]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    cases j <;> simp [g, signedChart]

theorem homogeneous_eval_chart {ι : Type} {F : MvPolynomial (Option ι) ℂ} {d : ℕ}
    (hf : F.IsHomogeneous d) (z : Option ι → ℂ) (hz : z none ≠ 0) :
    eval z F = z none ^ d * eval (fun i => -z (some i) / z none) (signedChart F) := by
  rw [eval_signedChart, ← hf.eval_smul]
  congr 2
  funext j
  cases j with
  | none => simp
  | some i =>
    simp only [Pi.smul_apply, smul_eq_mul, Option.elim_some, neg_div, neg_neg]
    exact (mul_div_cancel₀ _ hz).symm

variable {m h : ℕ}

/-- Complex coordinates of an actual real, normalized polar point. -/
def realPatchPoint (U : Matrix (Fin m) (Fin (2*h)) ℝ) : PencilIndex m h → ℂ :=
  Complex.ofRealHom ∘ polarPoint (constantMatrix ℝ m) (@directionMatrix ℝ _ m h) (U * Uᵀ)

theorem homogeneous_eval_patch {F : MvPolynomial (Option (PencilIndex m h)) ℂ} {d : ℕ}
    (hf : F.IsHomogeneous d) (U : Matrix (Fin m) (Fin (2*h)) ℝ)
    (hu : 0 < trace (constantMatrix ℝ m * (U * Uᵀ))) :
    eval (Complex.ofReal ∘ projection ℝ m h (U * Uᵀ)) F = 0 ↔
      eval (realPatchPoint U) (signedChart F) = 0 := by
  have hz : (Complex.ofReal ∘ projection ℝ m h (U * Uᵀ)) none ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'
  rw [homogeneous_eval_chart hf _ hz, mul_eq_zero, or_iff_right (pow_ne_zero d hz)]
  simp only [realPatchPoint, Function.comp_def, polarPoint, projection_some,
    projection_none, Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_neg]

/-- Any open parameter neighbourhood on which the denominator is positive
has the entire affine image hypersurface as its algebraic closure. -/
theorem patch_vanishingIdeal {F : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hf : F.IsHomogeneous F.totalDegree)
    (hgen : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q)
    {U₀ : Matrix (Fin m) (Fin (2*h)) ℝ} {V : Set (Matrix (Fin m) (Fin (2*h)) ℝ)}
    (hV : V ∈ 𝓝 U₀) (hp : ∀ U ∈ V, 0 < trace (constantMatrix ℝ m * (U * Uᵀ))) :
    vanishingIdeal ℂ (realPatchPoint '' V) = Ideal.span {signedChart F} := by
  apply le_antisymm
  · intro Q hQ
    obtain ⟨G, hg, he⟩ := exists_signedChart_lift Q
    rw [Ideal.mem_span_singleton, ← he]
    apply map_dvd signedChart
    apply (hgen G).mp
    apply relation_of_real_patch U₀
    filter_upwards [hV] with U hU
    rw [homogeneous_eval_patch hg U (hp U hU), he]
    have h := mem_vanishingIdeal_iff.mp hQ _ ⟨U,hU,rfl⟩
    rwa [aeval_eq_eval] at h
  apply (vanishingIdeal ℂ (realPatchPoint '' V)).span_singleton_le_iff_mem.mpr
  rintro _ ⟨U, hU, rfl⟩
  rw [aeval_eq_eval, ← homogeneous_eval_patch hf U (hp U hU)]
  have hs : (U * Uᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  have hr : (U * Uᵀ).rank ≤ 2*h :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
  rw [← projection_map_complex]
  exact (pencilCoordinates_eq_zero _).mp ((hgen F).mpr (dvd_refl _))
    ((U * Uᵀ).map Complex.ofReal) (hs.map _) (by rwa [rank_map_complex])

/-- The open Gram patch lies on the real topological boundary, and its
complex Zariski closure is exactly the single stated affine branch. -/
theorem pencil_real_patch_dense (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) ℂ} (hf : F.IsHomogeneous F.totalDegree)
    (hgen : ∀ Q, aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) :
    ∃ V : Set (Matrix (Fin m) (Fin (2*h)) ℝ), IsOpen V ∧ outerFrame hm ∈ V ∧
      realPatchPoint '' V ⊆ realPolarFrontier (pencilSet m h) ∧
      vanishingIdeal ℂ (realPatchPoint '' V) = Ideal.span {signedChart F} ∧
      zeroLocus ℂ (vanishingIdeal ℂ (realPatchPoint '' V)) =
        zeroLocus ℂ (Ideal.span {signedChart F}) := by
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp (pencil_patch h0 hm)
  have he := patch_vanishingIdeal hf hgen (ho.mem_nhds hv) (fun _ hu => (hV hu).1)
  refine ⟨V, ho, hv, ?_, he, congrArg (zeroLocus ℂ) he⟩
  rintro _ ⟨U,hU,rfl⟩
  exact ⟨_, (hV hU).2.1, rfl⟩

end Fawzi.B
