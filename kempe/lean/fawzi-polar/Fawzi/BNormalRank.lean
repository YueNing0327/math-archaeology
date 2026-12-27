import Fawzi.BComplexPatch
import Fawzi.BBoundaryRelation
import Fawzi.BNormal

/-! # B. A full-rank pulled-back normal on the real polar frontier

The rank condition is obtained at a single point chosen by density from a
whole real open patch. It is not a claim about every point of the image. -/

namespace Fawzi.B
open Matrix Filter Topology MvPolynomial

variable {m h : ℕ}

theorem full_gram_eventually (hm : 2*h < m) :
    ∀ᶠ U in 𝓝 (outerFrame hm), ((U * Uᵀ).map Complex.ofReal).rank = 2*h := by
  have hc : Continuous (fun U : Matrix (Fin m) (Fin (2*h)) ℝ => (Uᵀ * U).det) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
  have hn : ((outerFrame hm)ᵀ * outerFrame hm).det ≠ 0 := by
    rw [outerFrame_orthonormal, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [hc.continuousAt.eventually_ne hn] with U hu
  have he := Matrix.rank_of_det_ne_zero hu
  rw [Matrix.rank_transpose_mul_self, Fintype.card_fin] at he
  rwa [rank_map_complex, Matrix.rank_self_mul_transpose]

theorem gram_cast (U : Matrix (Fin m) (Fin (2*h)) ℝ) :
    (U * Uᵀ).map Complex.ofReal = U.map Complex.ofReal * (U.map Complex.ofReal)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem exists_real_normal_rank (h0 : 0 < h) (hm : 2*h < m)
    (F : MvPolynomial (Option (PencilIndex m h)) ℂ)
    (hf : ∀ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection ℂ m h Y) F = 0)
    (hd : ∃ i, ∃ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm ∧ Y.rank ≤ 2*h ∧
      eval (projection ℂ m h Y) (pderiv i F) ≠ 0) :
    ∃ U : Matrix (Fin m) (Fin (2*h)) ℝ,
      0 < (constantMatrix ℝ m * (U * Uᵀ)).trace ∧
      polarPoint (constantMatrix ℝ m) (@directionMatrix ℝ _ m h) (U * Uᵀ) ∈
        frontier (polar (pencilSet m h)) ∧
      ((U * Uᵀ).map Complex.ofReal).rank = 2*h ∧
      ((normal (coefficientMatrix ℂ) F).map
        (eval (projection ℂ m h ((U * Uᵀ).map Complex.ofReal)))).rank = m - 2*h := by
  obtain ⟨i,Y,hs,hr,hne⟩ := hd
  by_contra hn
  apply hne
  refine (pencilCoordinates_eq_zero _).mp (relation_of_real_patch (outerFrame hm) ?_) Y hs hr
  filter_upwards [pencil_patch h0 hm, pencil_patch_complex h0 hm, full_gram_eventually hm]
    with U hp hu hfull
  rw [← projection_map_complex]
  by_contra hv
  let z := projection ℂ m h ((U * Uᵀ).map Complex.ofReal)
  let N := (normal (coefficientMatrix ℂ) F).map (eval z)
  have hgram (V : Matrix (Fin m) (Fin (2*h)) ℂ) :
      eval (projection ℂ m h (V * Vᵀ)) F = 0 :=
    hf _ (gram_mem_symmetricRankCone V).1 (gram_mem_symmetricRankCone V).2
  have hkill : N * U.map Complex.ofReal = (0 : Matrix (Fin m) (Fin (2*h)) ℂ) := by
    unfold N z
    rw [gram_cast]
    exact normal_mul_factor (coefficientMatrix_isSymm ℂ) (projection ℂ m h)
      (fun _ _ => rfl) F hgram _
  have hlower : m ≤ 2*h + N.rank := by
    unfold N at hkill ⊢
    rw [normal_eval] at hkill ⊢
    exact hu _ hkill (fun hx => hv (congrFun hx i))
  have hprod : N * (U * Uᵀ).map Complex.ofReal = 0 := by
    rw [gram_cast, ← Matrix.mul_assoc, hkill, Matrix.zero_mul]
  have hupper := Matrix.rank_add_rank_le_card_of_mul_eq_zero hprod
  rw [hfull, Fintype.card_fin] at hupper
  exact hn ⟨U,hp.1,hp.2.1,hfull,show N.rank = m - 2*h by omega⟩

theorem exists_normal_rank (h0 : 0 < h) (hm : 2*h < m)
    (F : MvPolynomial (Option (PencilIndex m h)) ℂ)
    (hf : ∀ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection ℂ m h Y) F = 0)
    (hd : ∃ i, ∃ Y : Matrix (Fin m) (Fin m) ℂ, Y.IsSymm ∧ Y.rank ≤ 2*h ∧
      eval (projection ℂ m h Y) (pderiv i F) ≠ 0) :
    ∃ Y₀ : Matrix (Fin m) (Fin m) ℂ, Y₀.IsSymm ∧ Y₀.rank ≤ 2*h ∧
      m ≤ 2*h + ((normal (coefficientMatrix ℂ) F).map (eval (projection ℂ m h Y₀))).rank := by
  obtain ⟨U,_,_,hr,hn⟩ := exists_real_normal_rank h0 hm F hf hd
  refine ⟨(U * Uᵀ).map Complex.ofReal, ?_, hr.le, ?_⟩
  · rw [gram_cast]
    exact (gram_mem_symmetricRankCone _).1
  · rw [hn]
    omega

end Fawzi.B
