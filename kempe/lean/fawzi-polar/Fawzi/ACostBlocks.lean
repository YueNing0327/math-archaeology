import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Fawzi.APencilDefs
import Fawzi.ASchur

/-! A: the cost and cap constraints are exact scalar inequalities in the original
slice λ = 1. Only the first block is needed in the integer variant. -/

open Matrix
namespace Fawzi.A

section Diagonal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}

theorem diagBlocks_psd_iff :
    (fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩
  rintro ⟨ha, hd⟩
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    exact IsSymm.fromBlocks (isHermitian_iff_isSymm.mp ha.1) rfl
      (isHermitian_iff_isSymm.mp hd.1)
  intro x
  have hl := ha.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hr := hd.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero]
  simpa only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply] using add_nonneg hl hr

theorem diagBlocks_pd_iff :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩
  rintro ⟨ha, hd⟩
  have h := diagBlocks_psd_iff.mpr ⟨ha.posSemidef, hd.posSemidef⟩
  exact h.posDef_iff_isUnit.mpr (isUnit_fromBlocks_zero₂₁.mpr ⟨ha.isUnit, hd.isUnit⟩)

end Diagonal

theorem oneBlock_scalar (x : ℝ) : oneBlock x = x • (1 : Matrix Unit Unit ℝ) := by
  ext i j
  simp [oneBlock]

theorem oneBlock_psd_iff {x : ℝ} : (oneBlock x).PosSemidef ↔ 0 ≤ x := by
  refine ⟨fun h => h.diag_nonneg (i := ()), fun h => ?_⟩
  rw [oneBlock_scalar]
  exact PosSemidef.one.smul h

theorem oneBlock_pd_iff {x : ℝ} : (oneBlock x).PosDef ↔ 0 < x := by
  refine ⟨fun h => h.diag_pos (i := ()), fun h => ?_⟩
  rw [oneBlock_scalar]
  exact PosDef.one.smul h

theorem cost_pair_psd_iff {w z : ℝ} :
    (fromBlocks (oneBlock 1) (oneBlock (z/2)) (oneBlock (z/2)) (oneBlock w)).PosSemidef ↔
      z^2 / 4 ≤ w := by
  have hu : oneBlock 1 = 1 := by rw [oneBlock_scalar, one_smul]
  have hs : (oneBlock (z/2))ᴴ = oneBlock (z/2) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    rfl
  have he : oneBlock w - oneBlock (z/2) * oneBlock (z/2) = oneBlock (w - z^2/4) := by
    ext i j
    simp only [oneBlock, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_unique]
    ring
  let _ := (PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef).isUnit.invertible
  have hc := PosDef.fromBlocks₁₁ (oneBlock (z/2)) (oneBlock w)
    (PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef)
  rw [hs, inv_one, Matrix.mul_one, he, oneBlock_psd_iff, sub_nonneg] at hc
  rwa [hu]

theorem gridLMI_one_iff {a : ℕ} {x u w : ℝ} {Y : Matrix (GridIdx a) (GridIdx a) ℝ} :
    (gridLMI 1 x u Y w).PosSemidef ↔
      (fromBlocks (1 + Y) (gridX false x Y) (gridX false x Y) Y).PosSemidef ∧
      (gridLast Y.toBlocks₁₁.toBlocks₁₂)^2 / 4 ≤ w ∧ Y.trace / 2 + w ≤ u ∧ u ≤ 1 := by
  simp only [gridLMI, one_smul, diagBlocks_psd_iff, cost_pair_psd_iff, oneBlock_psd_iff,
    le_sub_iff_add_le, zero_add, add_comm w]

end Fawzi.A

