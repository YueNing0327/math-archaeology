import JointEntropy.SitePlane
import JointEntropy.QuartLift

/-! The two directions refer to the original incidence matrix of the
same plane. Reinsert the missing coordinate to put both sums on the
same ambient counting space. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid.Site
open Ramp Quart
variable {d m : ℕ}

def planePrice (p : ℝ) (I : Rows m) :=
  B (Quart.deck I) 1 + B (poor I) 1 - moneyAngle p I

theorem B_one (X : Set (Fin m)) : B X 1 = moment X + (frac X)^2/2 := by
  rw [B, len_one, cut, inter_eq_self_of_subset_left (strip_sub X)]
  rfl

theorem matrix_flip (A : Set (Cell (d+1) m)) {i r : Fin (d+1)} {j l : Fin d}
    (hj : i.succAbove j = r) (hl : r.succAbove l = i)
    (x : Cell (d+1) m) (a c : Fin m) :
    a ∈ matrix A i j (i.removeNth x) c ↔ c ∈ matrix A r l (r.removeNth x) a := by
  have hne : i ≠ r := hj ▸ i.ne_succAbove j
  simp only [Quart.matrix, slices, mem_ofPred_eq, Fin.insertNth_update, Fin.insertNth_removeNth,
    hj, hl, update_comm hne]

theorem angular_matrix (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1))
    (j : Fin d) (x : Cell d m) :
    tax p (slices A i) j x 1 = moneyAngle p (matrix A i j x) := by
  rw [tax, moneyAngle]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [span, inter_eq_self_of_subset_left (segment_sub a)]
  rfl

theorem price_matrix (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    Aprice p A i j = ∑ x, planePrice p (matrix A i j x) := by
  have hdeck (x : Cell d m) : line (foot A i) j x = Quart.deck (matrix A i j x) := by
    ext y
    simp only [line, foot, rowLength, tracks, strip_volume, Quart.deck, Quart.matrix, mem_ofPred_eq]
  have hpoor (x : Cell d m) : line (badBase (tracks A i)) j x = poor (matrix A i j x) := rfl
  simp only [Aprice, position, angular, planePrice, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    angular_matrix, hdeck, hpoor]

theorem matrix_sum (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) (f : Rows m → ℝ) :
    (∑ x : Cell (d+1) m, f (matrix A i j (i.removeNth x))) =
      (m:ℝ)*∑ x, f (matrix A i j x) := by
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) i
  rw [← e.sum_comp (fun x => f (matrix A i j (i.removeNth x))), Fintype.sum_prod_type]
  simp only [e, Fin.insertNthEquiv_apply, Fin.removeNth_insertNth, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end JointEntropy.Grid.Site
