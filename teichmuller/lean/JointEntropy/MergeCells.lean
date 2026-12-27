import JointEntropy.MergeSlab

/-! Collapse an occupied grid to its physical one-dimensional sections.
The 1/m factor is the length of one cell along the removed coordinate;
the remaining base is still counted with counting measure. -/

noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

/-- Any weight constant along each track has the same normalization. -/
private theorem cell_fold (A : Set (Cell (d+1) m)) (i : Fin (d+1))
    (f : Cell (d+1) m → ℝ) (g : Cell d m → ℝ)
    (h : ∀ x j, f (i.insertNth j x) = g x) :
    (∑ x, volume.real (tracks A i x) * g x) = 1/(m:ℝ) * weightSum f A := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [weightSum, ← e.sum_comp (A.indicator f), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (∑ j, A.indicator f (i.insertNth j x)) =
      ((slices A i x).ncard:ℝ) * g x := by
    have he (j : Fin m) :
        A.indicator f (i.insertNth j x) = (slices A i x).indicator (fun _ => g x) j := by
      simp only [indicator_apply, h, slices, mem_ofPred_eq]
    simp_rw [he]
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => g x) (Finset.subset_univ (slices A i x).toFinset)
  change volume.real (tracks A i x) * g x =
    1/(m:ℝ) * ∑ j, A.indicator f (i.insertNth j x)
  rw [tracks, strip_volume, frac, hs]
  ring

theorem cell_volume [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    blockVolume (foot A i) (rowLength (tracks A i)) =
      1/(m:ℝ) * weightSum (fun _ => 1) A := by
  rw [← cell_fold A i (fun _ => 1) (fun _ => 1) (fun _ _ => rfl), blockVolume, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_one]
  by_cases hx : x ∈ foot A i
  · exact indicator_of_mem hx _
  · have hz : volume.real (tracks A i x) = 0 :=
      le_antisymm (not_lt.mp hx) measureReal_nonneg
    rw [indicator_of_notMem hx, hz]

/-- The row's corrected length is independent of the inserted cell.
No cancellation by a possibly vanishing corrected length is needed. -/
theorem cell_recess [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    recess (tracks A i) =
      1/(m:ℝ) * weightSum (fun x => 1/cellLength A x i) A := by
  have hl (x : Cell d m) (j : Fin m) :
      line A i (i.insertNth j x) = slices A i x := by
    ext t
    simp [line, slices]
  have h (x : Cell d m) (j : Fin m) :
      1/cellLength A (i.insertNth j x) i = 1/correctedLengthAt 0.173 (tracks A i x) := by
    rw [cellLength, hl, tracks]
  rw [← cell_fold A i (fun x => 1/cellLength A x i)
    (fun x => 1/correctedLengthAt 0.173 (tracks A i x)) h, recess, weightSum, indicator_univ]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_one_div]

end JointEntropy.Grid
