import JointEntropy.MergeLateral
import JointEntropy.MergeCells
import JointEntropy.CutLengths

/-! Every direction in a tangential row is priced using the lengths of
one and the same open grid set. -/
noncomputable section
open MeasureTheory Set Teichmuller
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ}

theorem lengths_integral [NeZero m] (A : Set (Cell d m)) (k : Fin (d+1)) (f : Pt (d+1) → ℝ) :
    (m:ℝ)^d * (∫ x in region A, f (lengths k (region A) x)) =
    weightSum (fun x => f (k.insertNth 1 (cellLength A x))) A := by
  rw [← region_avg_integrable A (lengths_integrable A k f), weightSum_eq, weightSum_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [avg_eq_box]
  have he : (∫ y in box x, f (lengths k (region A) y)) =
      ∫ _ in box x, f (k.insertNth 1 (cellLength A x)) :=
    setIntegral_congr_fun (box_measurable x) fun _ hy => congrArg f (lengths_on_box A k hy)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [he, setIntegral_const, box_volume, smul_eq_mul, ← mul_assoc, one_div,
    mul_inv_cancel₀ (pow_pos hm d).ne', one_mul]

variable (a : Table (d+2)) (p r : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m))

theorem tangent_cell (x : Cell (d+1) m) :
    rowInvoice a p k 1.377 (midB r) (axis k i) (k.insertNth 1 (cellLength A x)) =
    edgeMean a p (axis k i) (axis k i) + 2*marginal a p (axis k i) k * (1/cellLength A x i) +
      ∑ j, marginal a p (axis k i) (side k i j) * cellSide r A i j x := by
  rw [rowInvoice, Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ i]
  have hz : marginal a p (axis k i) (k.succAbove i) = 0 := by simp [marginal, axis]
  rw [hz, zero_mul, zero_add]
  simp only [rowQuote, ite_true, ite_eq_right (k.succAbove_ne _), side, cellSide,
    midRowPrice, Fin.insertNth_apply_succAbove, axis]
  ring

theorem fullBill_eq [NeZero m] :
    (m:ℝ)^d * (∫ x in region A, rowInvoice a p k 1.377 (midB r) (axis k i)
        (lengths k (region A) x)) = fullBill a k i p r A := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h := lengths_integral A k (rowInvoice a p k 1.377 (midB r) (axis k i))
  rw [pow_succ, mul_right_comm, ← eq_div_iff hm.ne'] at h
  rw [h, fullBill, bill, cell_volume, cell_recess]
  simp only [lateral_cell, tangent_cell, weightSum_eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_one, mul_left_comm]
  ring

end JointEntropy.Grid
