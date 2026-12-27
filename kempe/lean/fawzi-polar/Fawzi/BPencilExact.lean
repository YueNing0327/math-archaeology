import Fawzi.BProjection
import Fawzi.BSlice
import Fawzi.BCompression

/-! # B. The exact symmetric kernel, independent homogeneous coordinates, and trace slice -/

namespace Fawzi.B
open Matrix Finset

variable {K : Type*} [Field K] {m h : ℕ} {Z : Matrix (Fin m) (Fin m) K}

theorem projection_zero_of_mem_momentKernel (h0 : 0 < h) (hz : Z ∈ momentKernel K m h) :
    projection K m h Z = 0 := by
  obtain ⟨⟨hs, hmom⟩, hc⟩ := hz
  have hline (s : ℕ) : (lineMatrix K m s 0 * Z).trace = 0 := by
    rw [trace_lineMatrix_mul hs]
    rcases Nat.eq_zero_or_pos (upperLine m s).card with he | hp
    · simp [moment, Finset.card_eq_zero.mp he]
    · exact hmom s 0 (lt_min h0 hp)
  funext i
  rcases i with _ | i
  · rw [projection_none, constantMatrix_eq_sum, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by
      rw [Matrix.smul_mul, Matrix.trace_smul, hline, smul_zero]
  · rw [projection_some, directionMatrix, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, hline, smul_zero, sub_zero]
    rcases i with _ | p
    · exact hc
    · rw [rawMatrix, trace_lineMatrix_mul hs]
      exact hmom _ _ (lt_min p.val.2.isLt p.property.1)

theorem mem_momentKernel_iff [CharZero K] (h0 : 0 < h) (hm : 2*h < m) :
    Z ∈ momentKernel K m h ↔ Z.IsSymm ∧ projection K m h Z = 0 :=
  ⟨fun hz => ⟨hz.1.1, projection_zero_of_mem_momentKernel h0 hz⟩,
   fun ⟨hs,hz⟩ => ⟨⟨hs,momentZero_of_projection_zero h0 hm hs hz⟩,
     trace_central_zero_of_projection_zero h0 hm hz⟩⟩

theorem coefficientMatrix_isSymm (K : Type*) [Field K] (i : Option (PencilIndex m h)) :
    (coefficientMatrix K i).IsSymm := by
  cases i with
  | none => exact constantMatrix_isSymm K _
  | some i => exact directionMatrix_isSymm K i

theorem coefficientMatrix_linearIndependent (K : Type*) [Field K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) : LinearIndependent K (@coefficientMatrix K _ m h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  change g none • constantMatrix K m +
    ∑ i : PencilIndex m h, g (some i) • directionMatrix K i = 0 at hg
  have mh : 0 < m := by omega
  have ht := congrArg Matrix.trace hg
  simp only [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
    trace_directionMatrix K mh, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.trace_zero, smul_eq_mul] at ht
  have hn := (mul_eq_zero.mp ht).resolve_right (trace_constantMatrix_ne_zero K mh)
  rw [hn, zero_smul, zero_add] at hg
  rintro (_ | i)
  · exact hn
  · exact (Fintype.linearIndependent_iff.mp (directionMatrix_linearIndependent K h0 hm))
      (fun j => g (some j)) hg i

def pencilSpace (K : Type*) [Field K] (m h : ℕ) :=
  Submodule.span K (Set.range (@coefficientMatrix K _ m h))

theorem mem_pencilSpace_iff [CharZero K] (h0 : 0 < h) (hm : 0 < m) :
    Z ∈ pencilSpace K m h ↔ removeTrace K m Z ∈ directionSpace K m h := by
  have hd : directionSpace K m h ≤ pencilSpace K m h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨some i, rfl⟩
  have hc : constantMatrix K m ∈ pencilSpace K m h :=
    Submodule.subset_span ⟨none, rfl⟩
  have hcc := removeTrace_constant_mem K h0 hm
  constructor
  · intro hz
    have hsub : pencilSpace K m h ≤ (directionSpace K m h).comap (removeTrace K m) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨(_ | i),rfl⟩
      · exact hcc
      · change removeTrace K m (directionMatrix K i) ∈ directionSpace K m h
        rw [removeTrace_apply, trace_directionMatrix K hm, zero_smul, sub_zero]
        exact Submodule.subset_span ⟨i,rfl⟩
    exact hsub hz
  · intro hz
    have he := (pencilSpace K m h).sub_mem hc (hd hcc)
    rw [removeTrace_apply, sub_sub_cancel] at he
    have he' := (pencilSpace K m h).smul_mem (constantMatrix K m).trace⁻¹ he
    rw [inv_smul_smul₀ (trace_constantMatrix_ne_zero K hm)] at he'
    have hZ := (pencilSpace K m h).add_mem (hd hz) ((pencilSpace K m h).smul_mem Z.trace he')
    rwa [removeTrace_apply, sub_add_cancel] at hZ

theorem trace_slice_iff (h0 : 0 < h) (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) :
    (∃ x : PencilIndex m h → ℝ, affineMatrix (constantMatrix ℝ m) (directionMatrix ℝ) x = A) ↔
    A ∈ pencilSpace ℝ m h ∧ A.trace = (constantMatrix ℝ m).trace := by
  constructor
  · rintro ⟨x,rfl⟩
    constructor
    · apply Submodule.add_mem
      · exact Submodule.subset_span ⟨none,rfl⟩
      · apply Submodule.sum_mem
        intro i _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i,rfl⟩)
    · simp [affineMatrix, Matrix.trace_add, Matrix.trace_sum, trace_directionMatrix ℝ hm]
  · rintro ⟨ha,ht⟩
    exact mem_trace_slice h0 hm A ((mem_pencilSpace_iff h0 hm).mp ha) ht

end Fawzi.B
