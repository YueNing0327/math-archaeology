import JointEntropy.QuartPlaneDefs

/-! Recover the physical coordinate pair of each row transfer. The
two pay sums are over the rows and columns of the same incidence
matrix. In particular no second compression is performed. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Quart

variable {d m : ℕ}

private theorem lift_rows (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (f : Set (Fin m) → ℝ) :
    (∑ x, f (line A i x)) = ∑ x, ∑ y, f (matrix A i j x y) := by
  have he (y : Fin m) (x : Cell d m) : line A i (i.insertNth y x) = slices A i x := by
    ext t
    simp only [line, slices, mem_ofPred_eq, Fin.update_insertNth]
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) i
  rw [← e.sum_comp (fun x => f (line A i x)), Fintype.sum_prod_type]
  simp only [e, Fin.insertNthEquiv_apply, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact (sum_update j (fun x => f (slices A i x))).symm

private theorem lift_cols (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (f : Set (Fin m) → ℝ) :
    (∑ x, f (line A (i.succAbove j) x)) = ∑ x, ∑ y, f (col (matrix A i j x) y) := by
  have he (y : Fin m) (x : Cell d m) :
      line A (i.succAbove j) (i.insertNth y x) = col (matrix A i j x) y := by
    ext t
    simp only [line, col, matrix, slices, mem_ofPred_eq, Fin.insertNth_update]
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) i
  rw [← e.sum_comp (fun x => f (line A (i.succAbove j) x)), Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [e, Fin.insertNthEquiv_apply, he]

private theorem matrix_deck (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell d m) : line (foot A i) j x = deck (matrix A i j x) := by
  ext y
  simp only [line, foot, rowLength, tracks, strip_volume, deck, matrix, mem_ofPred_eq]

private theorem matrix_due (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell d m) :
    gridT2 p (foot A i) (rowLength (tracks A i)) j x = due p (matrix A i j x) := by
  rw [gridT2, due]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have he : line (onTop (foot A i) (rowLength (tracks A i)) t) j x = up (matrix A i j x) t := by
    ext y
    simp only [line, onTop, foot, rowLength, tracks, strip_volume, up, matrix, mem_ofPred_eq]
    exact and_iff_right_of_imp (fun h => (mem_Ioi.mp ht).trans h)
  simp only [levelBill, matrix_deck, he]

theorem lift [NeZero d] [NeZero m] {p : ℝ} (_hp : 1 < p) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) (f : ℝ → ℝ) :
    (C p A i j = ∑ x, cost p (matrix A i j x)) ∧
    (V A = ∑ x, (∑ y, frac (matrix A i j x y))/(m:ℝ)) ∧
    (N p A i = ∑ x, (∑ y, premium p (matrix A i j x y))/(m:ℝ)) ∧
    (pi₀ f A i = ∑ x, (∑ y, pay f (matrix A i j x y))/(m:ℝ)) ∧
    (pi₀ f A (i.succAbove j) = ∑ x, (∑ y, pay f (col (matrix A i j x) y))/(m:ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hbad (x : Cell d m) : line (badBase (tracks A i)) j x = poor (matrix A i j x) := rfl
    simp only [C, transfer, projMass, widthCharge, cost, matrix_deck, matrix_due,
      hbad, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · have hs : seats A = ∑ x, frac (line A i x) := by
      simpa only [seats, weightSum, mul_one] using sum_line_density A i (fun _ => 1)
    rw [V, hs, lift_rows A i j frac, Finset.sum_div]
  · rw [N, charge, lift_rows A i j (premium p), Finset.sum_div]
  · rw [pi₀, weightSum, sum_line_density A i (fun X => f (frac X))]
    exact congrArg (· / (m:ℝ)) (lift_rows A i j (pay f)) |>.trans (Finset.sum_div ..)
  · rw [pi₀, weightSum, sum_line_density A (i.succAbove j) (fun X => f (frac X))]
    exact congrArg (· / (m:ℝ)) (lift_cols A i j (pay f)) |>.trans (Finset.sum_div ..)

end JointEntropy.Grid.Quart
