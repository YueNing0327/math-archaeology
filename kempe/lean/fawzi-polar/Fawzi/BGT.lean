import Fawzi.BGTDefs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals

/-!
## Counting the interlacing arrays

Each entry of the next row is summed over one independent half-open interval.
The Pascal difference telescopes that interval. Taking one forward difference
of each row except the first has determinant one.
-/

open Matrix Finset

noncomputable section
namespace Fawzi.B

private def stepDown (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

private theorem difference_det (n : ℕ) : (1 - stepDown n).det = 1 := by
  have h : (1 - stepDown n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [stepDown, hij.ne, show i.val ≠ j.val + 1 by omega]
  rw [det_of_isLowerTriangular _ h]
  simp [stepDown]

private theorem difference_rows {r : ℕ} (M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (i : Fin r) (j : Fin (r+1)) :
    ((1 - stepDown (r+1)) * M) i.succ j = M i.succ j - M i.castSucc j := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem i.castSucc (mem_univ _)]
  · simp [stepDown]
  intro k _ hk
  simp [stepDown, show i.val ≠ k.val from fun h => hk (Fin.ext h.symm)]

/-- Consecutive row differences preserve the determinant after dropping
a leading constant column of ones. -/
theorem det_row_diff {r : ℕ} (M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (hone : ∀ i, M i 0 = 1) :
    M.det =
      (Matrix.of fun i j : Fin r => M i.succ j.succ - M i.castSucc j.succ).det := by
  let A := (1 - stepDown (r+1)) * M
  have hd : A.det = M.det := by simp only [A, det_mul, difference_det, one_mul]
  have h0 : A 0 0 = 1 := by
    simp [A, Matrix.sub_mul, Matrix.mul_apply, stepDown, hone]
  rw [← hd, det_succ_column_zero, sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [h0, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul, one_mul]
    congr 1
    ext i j
    exact difference_rows M i j.succ
  intro k _ hk
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  simp [A, difference_rows, hone]

theorem sum_choose_interval {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    ∑ i ∈ Ico a b, (i.choose k : ℝ) = (b.choose (k+1) : ℝ) - a.choose (k+1) := by
  simpa only [Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right] using
    (sum_Ico_sub (fun i => (i.choose (k+1) : ℝ)) h)

theorem gtCount_det {r : ℕ} (y : Fin r → ℕ) (hy : StrictMono y) :
    (gtCount y : ℝ) = (Matrix.of fun i j : Fin r => ((y i).choose j.val : ℝ)).det := by
  induction r with
  | zero => simp [gtCount, det_isEmpty]
  | succ r ih =>
    let S := fun i : Fin r => Ico (y i.castSucc) (y i.succ)
    have hz (z : Fin r → ℕ) (h : z ∈ Fintype.piFinset S) : StrictMono z := by
      intro i j hij
      have hi := (mem_Ico.mp (Fintype.mem_piFinset.mp h i)).2
      have hj := (mem_Ico.mp (Fintype.mem_piFinset.mp h j)).1
      exact hi.trans_le ((hy.monotone (show i.succ ≤ j.castSucc from hij)).trans hj)
    rw [gtCount, Nat.cast_sum, det_row_diff _ (by simp)]
    let g := fun (_ : Fin r) (x : ℕ) (j : Fin r) => (x.choose j.val : ℝ)
    change (∑ z ∈ Fintype.piFinset S, (gtCount z : ℝ)) = _
    have hsum := (Matrix.detRowAlternating (n := Fin r) (R := ℝ)).toMultilinearMap.map_sum_finset
      (α := fun _ => ℕ) g S
    calc
      _ = ∑ z ∈ Fintype.piFinset S,
          (Matrix.of fun i j : Fin r => ((z i).choose j.val : ℝ)).det :=
        sum_congr rfl fun z h => ih z (hz z h)
      _ = (Matrix.of fun i => ∑ x ∈ S i, g i x).det := hsum.symm
      _ = _ := by
        congr 1
        ext i j
        rw [Matrix.of_apply, Finset.sum_apply, Matrix.of_apply]
        exact sum_choose_interval (Fin.strictMono_iff_lt_succ.mp hy i).le j.val

/-- Total over all strictly increasing top rows below m. -/
theorem gtCount_sum_det (m r : ℕ) :
    ((∑ s : ↥((Finset.range m).powersetCard r),
        gtCount (fun i => s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 i) : ℕ) : ℝ)
      = ∑ s : ↥((Finset.range m).powersetCard r), (Matrix.of fun i j : Fin r =>
        ((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 i).choose j.val : ℝ)).det := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun s _ => gtCount_det _ ?_
  exact (s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2).strictMono

/-- For m = r the only top row is the complete interval; its
binomial coefficient matrix is unit lower triangular. -/
theorem gt_det_normalization (r : ℕ) :
    (∑ s : ↥((Finset.range r).powersetCard r), (Matrix.of fun i j : Fin r =>
      ((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 i).choose j.val : ℝ)).det) = 1 := by
  let s₀ : ↥((range r).powersetCard r) :=
    ⟨range r, mem_powersetCard.mpr ⟨subset_rfl, card_range _⟩⟩
  rw [sum_eq_single_of_mem s₀ (mem_univ _)]
  · have he : (Fin.val : Fin r → ℕ) = s₀.val.orderEmbOfFin
        (mem_powersetCard.mp s₀.property).2 :=
      orderEmbOfFin_unique _ (fun i => mem_range.mpr i.isLt) (fun _ _ h => h)
    rw [← he]
    rw [det_of_isLowerTriangular]
    · simp
    · intro i j hij
      change i.val < j.val at hij
      simp [Nat.choose_eq_zero_of_lt hij]
  intro s _ hs
  have h := mem_powersetCard.mp s.property
  exact (hs (Subtype.ext (eq_of_subset_of_card_le h.1 (by rw [h.2, card_range])))).elim

end Fawzi.B



