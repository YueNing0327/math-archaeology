import Fawzi.Common
import Mathlib.Analysis.Matrix.Order

/-! The matrix side of duality. The trace cut of the whole positive cone is compact
for positive definite M, with no nonemptiness assumption on the index type. -/

open Matrix

namespace Fawzi

variable {κ : Type} [Fintype κ] {M Y : Matrix κ κ ℝ}

open scoped MatrixOrder in
theorem psd_factor (hY : Y.PosSemidef) : ∃ Z : Matrix κ κ ℝ, Y = Z * Zᵀ := by
  classical
  refine ⟨CFC.sqrt Y, ?_⟩
  rw [← conjTranspose_eq_transpose_of_trivial,
    (CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Y hY.nonneg]

theorem trace_psd_mul_factor_nonneg (hM : M.PosSemidef) (Z : Matrix κ κ ℝ) :
    0 ≤ (M * (Z * Zᵀ)).trace := by
  rw [trace_mul_cycle', ← Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial]
  exact (hM.conjTranspose_mul_mul_same Z).trace_nonneg

theorem trace_psd_mul_nonneg (hM : M.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (M * Y).trace := by
  obtain ⟨Z, rfl⟩ := psd_factor hY
  exact trace_psd_mul_factor_nonneg hM Z

theorem complement_of_trace_zero (hM : M.PosSemidef) {Z : Matrix κ κ ℝ}
    (h : (M * (Z * Zᵀ)).trace = 0) : M * Z = 0 := by
  obtain ⟨U, hU⟩ := psd_factor hM
  have hz : Uᵀ * Z = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      ← hU, ← trace_mul_cycle']
    exact h
  rw [hU, Matrix.mul_assoc, hz, Matrix.mul_zero]

theorem trace_pd_mul_pos (hM : M.PosDef) (hY : Y.PosSemidef) (hne : Y ≠ 0) :
    0 < (M * Y).trace := by
  classical
  obtain ⟨Z, rfl⟩ := psd_factor hY
  refine lt_of_le_of_ne (trace_psd_mul_factor_nonneg hM.posSemidef Z) fun h => hne ?_
  have hz := complement_of_trace_zero hM.posSemidef h.symm
  have h0 : Z = 0 := hM.isUnit.mul_left_cancel (hz.trans (Matrix.mul_zero _).symm)
  rw [h0, Matrix.zero_mul]

def dualCut (M : Matrix κ κ ℝ) : Set (Matrix κ κ ℝ) :=
  {Y | Y.PosSemidef ∧ (M * Y).trace ≤ 1}

open scoped Matrix.Norms.Elementwise in
theorem isCompact_dualCut (hM : M.PosDef) : IsCompact (dualCut M) := by
  classical
  have ht : Continuous (fun Y => (M * Y).trace) :=
    (continuous_const.mul continuous_id).matrix_trace
  have hc : IsClosed {Y : Matrix κ κ ℝ | Y.PosSemidef} := isClosed_setOfPred_posSemidef
  refine Metric.isCompact_of_isClosed_isBounded (hc.inter (isClosed_le ht continuous_const)) ?_
  have hs := (isCompact_sphere (0 : Matrix κ κ ℝ) 1).inter_right hc
  obtain ⟨C, hb⟩ := hs.exists_bound_of_continuousOn (ht.continuousOn.inv₀ (by
    intro Y h
    have hn : ‖Y‖ = 1 := by simpa using (Metric.mem_sphere.mp h.1)
    exact (trace_pd_mul_pos hM h.2 (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))).ne'))
  refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
  intro Y hY
  by_cases hn : Y = 0
  · rw [hn, norm_zero]
    exact le_max_right _ _
  have hpos := trace_pd_mul_pos hM hY.1 hn
  have hnorm := norm_pos_iff.mpr hn
  have hunit : ‖Y‖⁻¹ • Y ∈ Metric.sphere (0 : Matrix κ κ ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have H := hb _ ⟨hunit, hY.1.smul (inv_nonneg.mpr hnorm.le)⟩
  change ‖(M * (‖Y‖⁻¹ • Y)).trace⁻¹‖ ≤ C at H
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Real.norm_eq_abs] at H
  rw [abs_of_pos (inv_pos.mpr (mul_pos (inv_pos.mpr hnorm) hpos)),
    _root_.mul_inv_rev, inv_inv, ← div_eq_inv_mul] at H
  exact le_trans ((le_div_iff₀ hpos).mpr (mul_le_of_le_one_right hnorm.le hY.2))
    (H.trans (le_max_left _ _))

end Fawzi


