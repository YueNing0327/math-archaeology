import JointEntropy.RampPayDefs

/-! Reindex the new-wall terms in the cell derivative by face and
then by the remaining coordinates of that face. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Ramp

private theorem face_sum {d m : ℕ} (k : Fin (d+1)) (i : Fin m)
    (g : Cell (d+1) m → Cell d m → ℝ) :
    (∑ x : Cell (d+1) m, if x k = i then g x (fun j => x (k.succAbove j)) else 0) =
      ∑ y : Cell d m, g (k.insertNth i y) y := by
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) k
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ a : Fin m, ∑ y : Cell d m, if k.insertNth (α := fun _ => Fin m) a y k = i then
    g (k.insertNth (α := fun _ => Fin m) a y) (fun j => k.insertNth (α := fun _ => Fin m) a y (k.succAbove j)) else 0) = _
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Finset.sum_comm]
  simp

theorem wall_sum {d m : ℕ} (p : ℝ) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ)
    (t : ℝ) (i : Fin m) :
    (∑ x : Cell (d+1) m, (if 0 < f x then (∑ k : Fin (d+1),
      if x k = i then ∫ u in productBox (fun j => x (k.succAbove j)) t,
        rootCost p c (min (f x) t) (k.insertNth t u) else 0) else 0)) =
      ∑ k : Fin (d+1), onWall p c k (onFace f k i) t := by
  let G (k : Fin (d+1)) (x : Cell (d+1) m) (y : Cell d m) :=
    if 0 < f x then ∫ u in productBox y t,
      rootCost p c (min (f x) t) (k.insertNth t u) else 0
  refine Eq.trans (b := ∑ x : Cell (d+1) m, ∑ k : Fin (d+1), if x k = i then
      G k x (fun j => x (k.succAbove j)) else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : 0 < f x <;> simp [G, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [face_sum k i (G k)]
  simp only [G, onWall, weightSum, active, onFace, indicator_apply, mem_ofPred_eq]

end JointEntropy.Grid.Ramp
