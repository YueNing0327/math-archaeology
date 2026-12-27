import Fawzi.BSpan
import Fawzi.BPencilBasis
import Fawzi.Common

/-! # B. The trace slice, including a positive multiple of the central projector -/

namespace Fawzi.B
open Matrix Finset

variable {m h : ℕ}

theorem mem_trace_slice (h0 : 0 < h) (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ)
    (ha : removeTrace ℝ m A ∈ directionSpace ℝ m h)
    (ht : A.trace = (constantMatrix ℝ m).trace) :
    ∃ x : PencilIndex m h → ℝ,
      affineMatrix (constantMatrix ℝ m) (directionMatrix ℝ) x = A := by
  have hs := Submodule.sub_mem _ ha (removeTrace_constant_mem ℝ h0 hm)
  rw [removeTrace_apply, removeTrace_apply, ht, sub_sub_sub_cancel_right] at hs
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  exact ⟨x, by rw [affineMatrix, hx, add_sub_cancel]⟩

theorem trace_centralMatrix_pos (hm : 2*h < m) :
    0 < (centralMatrix ℝ m h).trace := by
  refine lt_of_le_of_ne ?_ (trace_centralMatrix_ne_zero ℝ hm).symm
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  simp only [Matrix.diag_apply, centralMatrix, Matrix.of_apply]
  split <;> simp

theorem central_witness (h0 : 0 < h) (hm : 2*h < m) :
    ∃ (x : PencilIndex m h → ℝ) (c : ℝ), 0 < c ∧
      affineMatrix (constantMatrix ℝ m) (directionMatrix ℝ) x = c • centralMatrix ℝ m h := by
  let c := (constantMatrix ℝ m).trace / (centralMatrix ℝ m h).trace
  have hc := trace_centralMatrix_pos hm
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < c := div_pos (constantMatrix_posDef m).trace_pos hc
  have ht : (c • centralMatrix ℝ m h).trace = (constantMatrix ℝ m).trace := by
    rw [Matrix.trace_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hc.ne'
  have ha : removeTrace ℝ m (c • centralMatrix ℝ m h) ∈ directionSpace ℝ m h := by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (removeTrace_raw_mem ℝ (none : PencilIndex m h))
  obtain ⟨x,hx⟩ := mem_trace_slice h0 (by omega) _ ha ht
  exact ⟨x,c,hp,hx⟩

end Fawzi.B
