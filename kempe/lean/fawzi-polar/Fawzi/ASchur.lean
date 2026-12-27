import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! A: exact matrix identities on the zero Schur-residual locus.

The equal-trace argument never needs to compare the two spectra. The auxiliary
matrix W satisfies XW = WX = Y, so cyclicity of trace applies to two rectangular
matrices even when the two diagonal blocks have different sizes. -/

open Matrix

namespace Fawzi.A

variable {ν ι κ : Type*}

section Full

variable [Fintype ν] [DecidableEq ν] {X Y : Matrix ν ν ℝ}

/-- The Schur criterion near the origin; only positivity of the top block is needed. -/
theorem mainBlock_iff_schur (hX : X.IsSymm) (hA : (1 + Y).PosDef) :
    (fromBlocks (1 + Y) X X Y).PosSemidef ↔
      (Y - X * (1 + Y)⁻¹ * X).PosSemidef := by
  let _ := hA.isUnit.invertible
  have hXt : Xᴴ = X := (isHermitian_iff_isSymm.mpr hX).eq
  simpa only [hXt] using PosDef.fromBlocks₁₁ X Y hA

/-- This direction applies to *every* feasible point, not just small points. -/
theorem schur_of_mainBlock (hX : X.IsSymm)
    (h : (fromBlocks (1 + Y) X X Y).PosSemidef) :
    (Y - X * (1 + Y)⁻¹ * X).PosSemidef := by
  have hY : Y.PosSemidef := h.submatrix Sum.inr
  exact (mainBlock_iff_schur hX (PosDef.one.add_posSemidef hY)).mp h

/-- Zero residual gives feasibility whenever the top block is positive definite. -/
theorem mainBlock_of_zero_schur (hX : X.IsSymm) (hA : (1 + Y).PosDef)
    (h : Y = X * (1 + Y)⁻¹ * X) :
    (fromBlocks (1 + Y) X X Y).PosSemidef := by
  rw [mainBlock_iff_schur hX hA, sub_eq_zero.mpr h]
  exact PosSemidef.zero

/-- The zero Schur equation itself implies invertibility. Otherwise Lean's
nonsingular inverse is zero, forcing Y = 0 and giving a contradiction. -/
theorem unit_of_zero_schur (h : Y = X * (1 + Y)⁻¹ * X) : IsUnit (1 + Y).det := by
  by_contra hn
  rw [nonsing_inv_apply_not_isUnit _ hn, Matrix.mul_zero, Matrix.zero_mul] at h
  simp [h] at hn

/-- W = X (I+Y)⁻¹ also equals (I+Y)⁻¹ X. Symmetry is not needed. -/
theorem intertwine_of_zero_schur (h : Y = X * (1 + Y)⁻¹ * X) :
    X * (1 + Y)⁻¹ = (1 + Y)⁻¹ * X := by
  have hu := unit_of_zero_schur h
  let W := X * (1 + Y)⁻¹
  have hw : W * X = Y := h.symm
  have hwa : W * (1 + Y) = X := nonsing_inv_mul_cancel_right _ _ hu
  have hi : (1 + Y)⁻¹ = 1 - W * W := by
    have he := mul_nonsing_inv (1 + Y) hu
    rw [Matrix.add_mul, Matrix.one_mul] at he
    have hs : W * W = Y * (1 + Y)⁻¹ := by
      change W * (X * (1 + Y)⁻¹) = _
      rw [← Matrix.mul_assoc, hw]
    rw [hs, eq_sub_iff_add_eq]
    exact he
  have hc : Commute W (1 + Y)⁻¹ := by
    rw [hi]
    exact (Commute.one_right W).sub_right ((Commute.refl W).mul_right (Commute.refl W))
  change W = (1 + Y)⁻¹ * X
  calc
    W = W * (1 + Y)⁻¹ * (1 + Y) := (nonsing_inv_mul_cancel_right _ _ hu).symm
    _ = (1 + Y)⁻¹ * X := by rw [hc.eq, Matrix.mul_assoc, hwa]

/-- Two useful rectangular factorizations after taking diagonal blocks. -/
theorem factor_of_zero_schur (h : Y = X * (1 + Y)⁻¹ * X) :
    ∃ W : Matrix ν ν ℝ, X * W = Y ∧ W * X = Y := by
  refine ⟨X * (1 + Y)⁻¹, ?_, h.symm⟩
  rw [intertwine_of_zero_schur h, ← Matrix.mul_assoc]
  exact h.symm

theorem commute_of_zero_schur (h : Y = X * (1 + Y)⁻¹ * X) : Commute X Y := by
  obtain ⟨W, h₁, h₂⟩ := factor_of_zero_schur h
  change X * Y = Y * X
  calc
    X * Y = X * (W * X) := by rw [h₂]
    _ = Y * X := by rw [← Matrix.mul_assoc, h₁]

theorem square_of_zero_schur (h : Y = X * (1 + Y)⁻¹ * X) : Y + Y * Y = X * X := by
  have hu := unit_of_zero_schur h
  have hcomm := (Commute.one_left X).add_left (commute_of_zero_schur h).symm
  calc
    Y + Y * Y = (1 + Y) * Y := by rw [Matrix.add_mul, Matrix.one_mul]
    _ = (1 + Y) * (X * (1 + Y)⁻¹ * X) := by rw [← h]
    _ = X * X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm.eq,
        mul_nonsing_inv_cancel_right _ _ hu]

end Full

section Blocks

variable [Fintype ι] [Fintype κ]
variable {Y₁ : Matrix ι ι ℝ} {Y₂ : Matrix κ κ ℝ} {U : Matrix ι κ ℝ}

theorem trace_diagBlocks (Y₁ : Matrix ι ι ℝ) (Y₂ : Matrix κ κ ℝ) :
    (fromBlocks Y₁ 0 0 Y₂).trace = Y₁.trace + Y₂.trace := by
  simp only [trace, Fintype.sum_sum_type, diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

theorem trace_gram (U : Matrix ι κ ℝ) :
    (U * Uᵀ).trace = ∑ i, ∑ j, (U i j)^2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- A fact about rectangular products, independent of symmetry or positivity. -/
theorem equal_trace_of_factor {V : Matrix κ ι ℝ} {W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (h₁ : fromBlocks 0 U V 0 * W = fromBlocks Y₁ 0 0 Y₂)
    (h₂ : W * fromBlocks 0 U V 0 = fromBlocks Y₁ 0 0 Y₂) :
    Y₁.trace = Y₂.trace := by
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_inj] at h₁ h₂
  rw [← h₁.1, ← h₂.2.2.2, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero,
    trace_mul_comm]

/-- Extract equation (9) with the first two column blocks grouped together. -/
theorem cross_equation_of_square {R A T L Q P M : Matrix ι ι ℝ} {B C : Matrix ι κ ℝ}
    (h : fromBlocks R A Aᵀ T + fromBlocks R A Aᵀ T * fromBlocks R A Aᵀ T =
      fromCols (fromBlocks L Q P M) (fromRows B C) *
        (fromCols (fromBlocks L Q P M) (fromRows B C))ᵀ) :
    A + (R * A + A * T) = L * Pᵀ + Q * Mᵀ + B * Cᵀ := by
  simp only [transpose_fromCols, transpose_fromRows, fromBlocks_transpose,
    fromCols_mul_fromRows, fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_add,
    fromBlocks_inj] at h
  exact h.2.1

variable [DecidableEq ι] [DecidableEq κ]

/-- The unscaled zero-residual equation for either version of route A. -/
def ZeroSchur (Y₁ : Matrix ι ι ℝ) (Y₂ : Matrix κ κ ℝ) (U : Matrix ι κ ℝ) : Prop :=
  fromBlocks Y₁ 0 0 Y₂ =
    fromBlocks 0 U Uᵀ 0 * (1 + fromBlocks Y₁ 0 0 Y₂)⁻¹ * fromBlocks 0 U Uᵀ 0

theorem equal_trace_of_zero_schur (h : ZeroSchur Y₁ Y₂ U) : Y₁.trace = Y₂.trace := by
  obtain ⟨W, h₁, h₂⟩ := factor_of_zero_schur h
  exact equal_trace_of_factor h₁ h₂

/-- The two equations (7) in the contact construction. -/
theorem block_squares_of_zero_schur (h : ZeroSchur Y₁ Y₂ U) :
    Y₁ + Y₁ * Y₁ = U * Uᵀ ∧ Y₂ + Y₂ * Y₂ = Uᵀ * U := by
  have hs := square_of_zero_schur h
  simp only [fromBlocks_multiply, fromBlocks_add, fromBlocks_inj, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero] at hs
  exact ⟨hs.1, hs.2.2.2⟩

/-- Equation (8), using only symmetry of Y₁ and the explicit Frobenius balance. -/
theorem half_trace_of_zero_schur {x z : ℝ} (h : ZeroSchur Y₁ Y₂ U)
    (hY : Y₁.IsSymm)
    (hb : (∑ i, ∑ j, (U i j)^2) = (∑ i, ∑ j, (Y₁ i j)^2) + x^2 - z^2) :
    (fromBlocks Y₁ 0 0 Y₂).trace / 2 = x^2 - z^2 := by
  have he := congrArg Matrix.trace (block_squares_of_zero_schur h).1
  rw [trace_add] at he
  rw [← trace_gram, ← trace_gram, hY.eq] at hb
  rw [trace_diagBlocks, ← equal_trace_of_zero_schur h]
  linarith

/-- Both costs: c = 1/4 for the original matrix and c = 0 for the integer variant. -/
theorem cost_of_zero_schur {x z : ℝ} (c : ℝ) (h : ZeroSchur Y₁ Y₂ U)
    (hY : Y₁.IsSymm)
    (hb : (∑ i, ∑ j, (U i j)^2) = (∑ i, ∑ j, (Y₁ i j)^2) + x^2 - z^2) :
    (fromBlocks Y₁ 0 0 Y₂).trace / 2 + c * z^2 = x^2 - (1 - c) * z^2 := by
  rw [half_trace_of_zero_schur h hY hb]
  ring

end Blocks
end Fawzi.A


