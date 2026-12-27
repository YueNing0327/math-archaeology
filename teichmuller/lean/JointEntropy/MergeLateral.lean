import JointEntropy.MergeSlab
import JointEntropy.MergeMatrix

/-! Regroup the lateral area by the original cells. Each two-coordinate
slice is counted once for every possible value of its base coordinate. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

private theorem lateral_entry (r : ℝ) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) (x : Cell d m) (s t : Fin m) :
    (slices A i (update x j s)).indicator
      (tablePrice r (fun k => slices A i (update x j k)) s) t =
    A.indicator (cellSide r A i j) (i.insertNth t (update x j s)) := by
  simp only [indicator_apply, tablePrice, cellSide, cellLength, slices, line, mem_ofPred_eq,
    Fin.update_insertNth, ← Fin.insertNth_update, update_idem]

private theorem lateral_reindex (r : ℝ) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) :
    (∑ x : Cell d m, ∑ s : Fin m, ∑ t : Fin m, (slices A i (update x j s)).indicator
      (tablePrice r (fun k => slices A i (update x j k)) s) t) =
    (m:ℝ) * weightSum (cellSide r A i j) A := by
  let f := A.indicator (cellSide r A i j)
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  simp_rw [lateral_entry]
  rw [sum_update j (fun x => ∑ t : Fin m, f (i.insertNth t x)), weightSum, ← e.sum_comp f,
    Fintype.sum_prod_type]
  rfl

theorem lateral_cell [NeZero m] (r : ℝ) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) :
    lateral r (foot A i) (tracks A i) j = 1/(m:ℝ) * weightSum (cellSide r A i j) A := by
  have hrow (x : Cell d m) :
      area r (strip (line (foot A i) j x)) (traceRows (tracks A i) j x) =
      (1/(m:ℝ))^2 * ∑ s : Fin m, ∑ t : Fin m, (slices A i (update x j s)).indicator
        (tablePrice r (fun k => slices A i (update x j k)) s) t :=
    area_matrix r (fun k => slices A i (update x j k))
  simp_rw [lateral, hrow]
  rw [← Finset.mul_sum, lateral_reindex, ← mul_assoc]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

end JointEntropy.Grid
