import Fawzi.BPatch
import Fawzi.BCast
import Fawzi.BPencilExact

/-! # B. The real open patch controls complex annihilators
The two real annihilators are multiples of the *same* real matrix.
Taking the real part of an arbitrary high-rank matrix alone would not justify
the rank comparison. -/

namespace Fawzi.B
open Matrix Filter Topology

variable {m h : ℕ}

theorem complex_annihilator_scalar (U : Matrix (Fin m) (Fin (2*h)) ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ)
    (hu : ∀ (t : ℝ) (y : PencilIndex m h → ℝ),
      (t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i) * U =
        (0 : Matrix (Fin m) (Fin (2*h)) ℝ) →
      t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i = t • X)
    (x : Option (PencilIndex m h) → ℂ)
    (hz : (∑ i, x i • coefficientMatrix ℂ i) * U.map Complex.ofReal =
      (0 : Matrix (Fin m) (Fin (2*h)) ℂ)) :
    (∑ i, x i • coefficientMatrix ℂ i) = x none • X.map Complex.ofReal := by
  let Z := ∑ i, x i • coefficientMatrix ℂ i
  change Z * U.map Complex.ofReal = (0 : Matrix (Fin m) (Fin (2*h)) ℂ) at hz
  change Z = x none • X.map Complex.ofReal
  have he (v : Option (PencilIndex m h) → ℝ)
      (h : (∑ i, v i • coefficientMatrix ℝ i) * U = 0) :
      (∑ i, v i • coefficientMatrix ℝ i) = v none • X := by
    rw [Fintype.sum_option] at h ⊢
    exact hu _ (fun i => v (some i)) h
  have hre : Z.map Complex.re = ∑ i, (x i).re • coefficientMatrix ℝ i := by
    ext a b
    simp [Z, Matrix.sum_apply, ← coefficientMatrix_map_complex, Complex.re_sum]
  have him : Z.map Complex.im = ∑ i, (x i).im • coefficientMatrix ℝ i := by
    ext a b
    simp [Z, Matrix.sum_apply, ← coefficientMatrix_map_complex, Complex.im_sum]
  have hr : Z.map Complex.re = (x none).re • X := by
    rw [hre]
    apply he (fun i => (x i).re)
    rw [← hre]
    ext a b
    have hd := congrArg (fun A : Matrix (Fin m) (Fin (2*h)) ℂ => (A a b).re) hz
    simpa [Matrix.mul_apply, Complex.re_sum] using hd
  have hi : Z.map Complex.im = (x none).im • X := by
    rw [him]
    apply he (fun i => (x i).im)
    rw [← him]
    ext a b
    have hd := congrArg (fun A : Matrix (Fin m) (Fin (2*h)) ℂ => (A a b).im) hz
    simpa [Matrix.mul_apply, Complex.im_sum] using hd
  apply Matrix.ext
  intro a b
  apply Complex.ext
  · simpa using congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A a b) hr
  · simpa using congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A a b) hi

theorem pencil_patch_complex (h0 : 0 < h) (hm : 2*h < m) :
    ∀ᶠ U in 𝓝 (outerFrame hm), ∀ (x : Option (PencilIndex m h) → ℂ),
      (∑ i, x i • coefficientMatrix ℂ i) * U.map Complex.ofReal =
        (0 : Matrix (Fin m) (Fin (2*h)) ℂ) → x ≠ 0 →
      m ≤ 2*h + (∑ i, x i • coefficientMatrix ℂ i).rank := by
  filter_upwards [pencil_patch_unique h0 hm] with U hu
  obtain ⟨X,hr,hX⟩ := hu
  intro x hz hx
  have he := complex_annihilator_scalar U X hX x hz
  have hne : x none ≠ 0 := by
    intro ht
    rw [ht, zero_smul] at he
    exact hx (funext ((Fintype.linearIndependent_iff.mp
      (coefficientMatrix_linearIndependent ℂ h0 hm)) x he))
  rwa [he, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
    rank_map_complex]

end Fawzi.B
