import Fawzi.Body
import Fawzi.ASchur
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-! A: preservation of the symmetric block subspace by the full matrix
zero-residual solution. The argument is uniform in the off-diagonal block. -/

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Fawzi.A

variable {ν ι κ : Type*}

/-- The map Y ↦ Y + Y² reflects intertwiners inside the norm-1/2 ball.
In particular this includes both a possible failure of symmetry and a
possible failure to commute with a block projection. -/
theorem intertwine_of_small_quadratic {R : Type*} [NormedRing R] {Y W D : R}
    (hsmall : ‖Y‖ + ‖W‖ < 1) (h : (Y + Y * Y) * D = D * (W + W * W)) :
    Y * D = D * W := by
  let Z := Y * D - D * W
  suffices Z = 0 from sub_eq_zero.mp this
  have hZ : -(Y * Z + Z * W) = Z := by
    change -(Y * (Y * D - D * W) + (Y * D - D * W) * W) = Y * D - D * W
    calc
      _ = Y * D - D * W - ((Y + Y * Y) * D - D * (W + W * W)) := by noncomm_ring
      _ = Y * D - D * W := by rw [h, sub_self, sub_zero]
  by_contra hn
  have hlt : ‖Z‖ < ‖Z‖ := calc
    ‖Z‖ = ‖Y * Z + Z * W‖ := by rw [← norm_neg (Y * Z + Z * W), hZ]
    _ ≤ ‖Y * Z‖ + ‖Z * W‖ := norm_add_le _ _
    _ ≤ ‖Y‖ * ‖Z‖ + ‖Z‖ * ‖W‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (‖Y‖ + ‖W‖) * ‖Z‖ := by ring
    _ < ‖Z‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hsmall
  exact (lt_irrefl _ hlt)

section
variable [Fintype ν] [DecidableEq ν] {X Y : Matrix ν ν ℝ}

theorem symmetric_of_small_zero_schur (hX : X.IsSymm) (hsmall : ‖Y‖ < 1/2)
    (h : Y = X * (1 + Y)⁻¹ * X) : Y.IsSymm := by
  have hs := square_of_zero_schur h
  have ht : Yᵀ + Yᵀ * Yᵀ = X * X := by
    simpa only [transpose_add, transpose_mul, hX.eq] using congrArg Matrix.transpose hs
  have he : (Yᵀ + Yᵀ * Yᵀ) * 1 = 1 * (Y + Y * Y) := by
    rw [ht, hs, Matrix.one_mul, Matrix.mul_one]
  have hb : ‖Yᵀ‖ + ‖Y‖ < 1 := by
    rw [frobenius_norm_transpose]
    linarith
  change Yᵀ = Y
  simpa only [Matrix.one_mul, Matrix.mul_one] using intertwine_of_small_quadratic hb he

end

section
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {U : Matrix ι κ ℝ}

theorem block_diagonal_of_small_zero_schur (hsmall : ‖Y‖ < 1/2)
    (h : Y = fromBlocks 0 U Uᵀ 0 * (1 + Y)⁻¹ * fromBlocks 0 U Uᵀ 0) :
    Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 := by
  let D := fromBlocks (1 : Matrix ι ι ℝ) 0 0 (0 : Matrix κ κ ℝ)
  have he : (Y + Y * Y) * D = D * (Y + Y * Y) := by
    rw [square_of_zero_schur h]
    simp only [D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  have hb : ‖Y‖ + ‖Y‖ < 1 := by linarith
  have hc := intertwine_of_small_quadratic hb he
  rw [← fromBlocks_toBlocks Y] at hc
  simp only [D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, fromBlocks_inj] at hc
  exact ⟨hc.2.1.symm, hc.2.2.1⟩

end

/-- An open positivity test without restricting the ambient type to the symmetric subtype. -/
theorem eventually_one_add_posDef (ν : Type) [Fintype ν] [DecidableEq ν] :
    ∀ᶠ Y : Matrix ν ν ℝ in 𝓝 0, Y.IsSymm → (1 + Y).PosDef := by
  let A : Matrix ν ν ℝ → Matrix ν ν ℝ := fun Y => 1 + (1 / 2 : ℝ) • (Y + Yᵀ)
  have ha : Continuous A := by
    unfold A
    fun_prop
  have hs : ∀ Y, (A Y).IsSymm := by
    intro Y
    change (A Y)ᵀ = A Y
    simp only [A, transpose_add, transpose_one, transpose_smul, transpose_transpose]
    rw [add_comm Yᵀ Y]
  have hz : (A 0).PosDef := by
    simpa only [A, transpose_zero, add_zero, smul_zero] using
      (PosDef.one : (1 : Matrix ν ν ℝ).PosDef)
  filter_upwards [(isOpen_posDef_of_isSymm ha hs).mem_nhds hz] with Y hY
  intro hy
  change (1 + (1 / 2 : ℝ) • (Y + Yᵀ)).PosDef at hY
  rwa [hy.eq, ← two_smul ℝ Y, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_smul] at hY

/-- The full-space zero Schur solution belongs to the required symmetric
block subspace. No symmetry or block condition on the initial Y is assumed. -/
theorem eventually_zero_schur_structure (ι κ : Type)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    ∀ᶠ Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ in 𝓝 0, ∀ U : Matrix ι κ ℝ,
      Y = fromBlocks 0 U Uᵀ 0 * (1 + Y)⁻¹ * fromBlocks 0 U Uᵀ 0 →
      Y.IsSymm ∧ Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧ (1 + Y).PosDef := by
  have hs : ∀ᶠ Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ in 𝓝 0, ‖Y‖ < 1/2 :=
    Metric.eventually_nhds_iff_ball.mpr ⟨1/2, by norm_num, fun Y hY => by
      simpa only [Metric.mem_ball, dist_zero_right] using hY⟩
  filter_upwards [hs, eventually_one_add_posDef (ι ⊕ κ)] with Y hY hp
  intro U h
  have hx : (fromBlocks 0 U Uᵀ 0).IsSymm :=
    IsSymm.fromBlocks (by exact rfl) rfl (by exact rfl)
  have hy := symmetric_of_small_zero_schur hx hY h
  obtain ⟨h₁, h₂⟩ := block_diagonal_of_small_zero_schur hY h
  exact ⟨hy, h₁, h₂, hp hy⟩

end Fawzi.A


