import Fawzi.BSpan

/-! # B. The kernel of the concrete projection
The traceless basis change is undone before using the Vandermonde moment
criterion. The direction span alone would not give these equations. -/

namespace Fawzi.B
open Matrix Finset

variable {K : Type*} [Field K] {m h : ℕ} {Z : Matrix (Fin m) (Fin m) K}

theorem trace_mul_eq_zero_of_directionSpace (hz : projection K m h Z = 0)
    {A : Matrix (Fin m) (Fin m) K} (ha : A ∈ directionSpace K m h) :
    (A * Z).trace = 0 := by
  obtain ⟨x,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ha
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro i _
  have he : (directionMatrix K i * Z).trace = 0 := congrFun hz (some i)
  rw [Matrix.smul_mul, Matrix.trace_smul, he, smul_zero]

theorem trace_mul_eq_zero_of_removeTrace [CharZero K]
    (h0 : 0 < h) (hm : 0 < m) (hz : projection K m h Z = 0)
    {A : Matrix (Fin m) (Fin m) K} (ha : removeTrace K m A ∈ directionSpace K m h) :
    (A * Z).trace = 0 := by
  have hc : (constantMatrix K m * Z).trace = 0 := congrFun hz none
  have he := trace_mul_eq_zero_of_directionSpace hz (removeTrace_constant_mem K h0 hm)
  rw [removeTrace_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, hc, zero_sub, neg_eq_zero] at he
  have he' := (mul_eq_zero.mp he).resolve_left (trace_constantMatrix_ne_zero K hm)
  have hf := trace_mul_eq_zero_of_directionSpace hz ha
  rwa [removeTrace_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, he', smul_zero, sub_zero] at hf

theorem momentZero_of_projection_zero [CharZero K] (h0 : 0 < h) (hm : 2*h < m)
    (hs : Z.IsSymm) (hz : projection K m h Z = 0) : MomentZero Z h := by
  intro s a ha
  rw [← trace_lineMatrix_mul hs]
  exact trace_mul_eq_zero_of_removeTrace h0 (by omega) hz
    (removeTrace_line_mem K (by omega) ha)

theorem trace_central_zero_of_projection_zero [CharZero K] (h0 : 0 < h) (hm : 2*h < m)
    (hz : projection K m h Z = 0) : (centralMatrix K m h * Z).trace = 0 :=
  trace_mul_eq_zero_of_removeTrace h0 (by omega) hz
    (removeTrace_raw_mem K (none : PencilIndex m h))

end Fawzi.B
