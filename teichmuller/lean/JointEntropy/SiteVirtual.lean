import JointEntropy.SiteVirtualCell
import JointEntropy.SiteMoney

/-! Differentiate the sum over the original base. A wall at index i uses
the entire original fibre of each cell whose k-th coordinate equals i. -/
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ} {p t : ℝ}

theorem virtual_zero {c : Pt (d+1)} {D : Set (Cell (d+1) m)} {f : Fibres (d+1) m} :
    virtual p c D f 0 = 0 := by
  have he (x : Cell (d+1) m) : productBox x 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have h := hy 0 (mem_univ _)
    simp [span] at h
  simp [virtual, weightSum_eq, he]

private theorem normal_sum {D : Set (Cell (d+1) m)} {f : Fibres (d+1) m}
    (hf : stands D f) (i : Fin m) (g : Cell (d+1) m → ℝ) :
    (∑ x ∈ D.toFinite.toFinset, if i ∈ f x then g x else 0) =
      weightSum g (sectionAt f i) := by
  rw [← weightSum_eq, weightSum, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D
  · simp [indicator_apply, sectionAt, hx]
  · simp [sectionAt, hx, hf x hx]

private theorem wall_cell_sum (D : Set (Cell (d+1) m)) (k : Fin (d+1)) (i : Fin m)
    (g : Cell (d+1) m → Cell d m → ℝ) :
    (∑ x ∈ D.toFinite.toFinset,
      if x k = i then g x (fun j => x (k.succAbove j)) else 0) =
      weightSum (fun y => g (k.insertNth i y) y) (piece D k i) := by
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) k
  rw [← weightSum_eq, weightSum, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [e, Fin.insertNthEquiv_apply, piece, indicator_apply, mem_ofPred_eq,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_true]
  · intro a _ ha
    simp [e, indicator_apply, ha]
  · simp

private theorem wall_virtual_sum (p : ℝ) (c : Pt (d+1))
    (D : Set (Cell (d+1) m)) (f : Fibres (d+1) m) (i : Fin m) (t : ℝ) :
    (∑ x ∈ D.toFinite.toFinset, ∑ k : Fin (d+1), if x k = i then
        ∫ u in productBox (fun j => x (k.succAbove j)) t, tab p c (f x) (k.insertNth t u) t
      else 0) =
      ∑ k, realWall p c k (piece D k i) (border f k i) t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact wall_cell_sum D k i (fun x y => ∫ u in productBox y t, tab p c (f x) (k.insertNth t u) t)

theorem virtual_deriv [NeZero m] {c : Pt (d+1)} (hp : 1 < p) (hc : 0 ≤ c)
    {D : Set (Cell (d+1) m)} {f : Fibres (d+1) m} (hf : stands D f)
    {i : Fin m} (h : t ∈ segment i) :
    HasDerivAt (virtual p c D f) (normal p c (sectionAt f i) t +
      ∑ k, realWall p c k (piece D k i) (border f k i) t) t := by
  have hd := HasDerivAt.fun_sum (u := D.toFinite.toFinset) fun x _ =>
    virtual_cell_deriv hp hc x (f x) h
  rw [Finset.sum_add_distrib, wall_virtual_sum p c D f i t] at hd
  have hn := normal_sum hf i
    (fun x => ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t)))
  rw [hn] at hd
  unfold virtual
  simp_rw [weightSum_eq]
  exact hd

end JointEntropy.Grid.Site
