import JointEntropy.SiteDefs

/-! The positions of the occupied cells remain fixed as the cube grows.
A single derivative accounts for all coordinate faces that enter at t. -/
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ} {t : ℝ}

theorem money_cont {w : Pt d → ℝ} (hw : Continuous w) (E : Set (Cell d m)) :
    Continuous (money E w) := by
  unfold money
  simp_rw [weightSum_eq]
  exact continuous_finsetSum _ fun x _ => box_continuous x hw

theorem money_zero {w : Pt (d+1) → ℝ} (E : Set (Cell (d+1) m)) :
    money E w 0 = 0 := by
  have he (x : Cell (d+1) m) : productBox x 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have h := hy 0 (mem_univ _)
    simp [span] at h
  simp [money, weightSum_eq, he]

private theorem face_sum (E : Set (Cell (d+1) m)) (k : Fin (d+1)) (i : Fin m)
    (g : Cell d m → ℝ) :
    (∑ x ∈ E.toFinite.toFinset,
      if x k = i then g (fun j => x (k.succAbove j)) else 0) =
      weightSum g (piece E k i) := by
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) k
  rw [← weightSum_eq, weightSum, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [e, Fin.insertNthEquiv_apply, piece, indicator_apply, mem_ofPred_eq,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_true]
  · intro a _ ha
    simp [e, indicator_apply, ha]
  · simp

theorem money_deriv [NeZero m] {w : Pt (d+1) → ℝ} (hw : Continuous w)
    (E : Set (Cell (d+1) m)) {i : Fin m} (h : t ∈ segment i) :
    HasDerivAt (money E w) (sliceSum w E i t) t := by
  have hd := HasDerivAt.fun_sum (u := E.toFinite.toFinset) fun x _ => box_deriv x h hw
  rw [Finset.sum_comm] at hd
  have hs (k : Fin (d+1)) := face_sum E k i
    (fun x => ∫ y in productBox x t, w (k.insertNth t y))
  simp_rw [hs] at hd
  unfold money
  simp_rw [weightSum_eq]
  exact hd

end JointEntropy.Grid.Site
