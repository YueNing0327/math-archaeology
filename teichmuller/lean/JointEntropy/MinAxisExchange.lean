import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisSectorRefund
import JointEntropy.GridUpdate

/-! Transfer across adjacent coordinate planes. Both sides count the
same bad line with the same multiplicity. The real slice integrals
agree by the sector refund, including coincident cell labels. -/

open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart

variable {n m : ℕ}

theorem reserved_int (I : Rows m) (l : Fin m) :
    IntegrableOn (fun x => reserved x I) (segment l) :=
  integrable_finsetSum _ (fun i _ => (deposit_int l i).integrable)

theorem served_int (I : Rows m) (l : Fin m) :
    IntegrableOn (fun x => served x I) (segment l) :=
  integrable_finsetSum _ (fun i _ => (draw_int l i).integrable)

private theorem reserve_sum (I : Rows m) (l : Fin m) :
    (∫ x in segment l, reserved x I) =
      ∑ i ∈ (poor I).toFinset, ∫ x in segment i, draw x l := by
  unfold reserved
  rw [integral_finsetSum _ (fun i _ => (deposit_int l i).integrable)]
  exact Finset.sum_congr rfl (fun i _ => (refund i l).symm)

private theorem serve_sum (I : Rows m) (l : Fin m) :
    (∫ x in segment l, served x I) =
      ∑ i ∈ (poor I).toFinset, ∫ x in segment l, draw x i :=
  integral_finsetSum _ (fun i _ => (draw_int l i).integrable)

private theorem count_lines (A : Set (Cell n m)) {i j k : Fin n} (hik : i ≠ k)
    (G : Fin m → Fin m → ℝ) :
    (∑ a : Cell n m, ∑ z ∈ (poor (plane A a j k)).toFinset, G (a i) z) =
      (m:ℝ) * ∑ a : Cell n m, if bad (line A j a) then G (a i) (a k) else 0 := by
  rw [← sum_update k (fun a => if bad (line A j a) then G (a i) (a k) else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_indicator_subset (G (a i))
    (Finset.subset_univ (poor (plane A a j k)).toFinset), Set.coe_toFinset]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [indicator_apply, poor, mem_ofPred_eq, plane, bad, update_of_ne hik, update_self]

theorem exchange (A : Set (Cell n m)) {i j k : Fin n} (_hij : i ≠ j) (_hjk : j ≠ k)
    (hki : k ≠ i) :
    (∑ a : Cell n m, ∫ x in segment (a i), reserved x (plane A a j k)) =
      ∑ a : Cell n m, ∫ x in segment (a k), served x (plane A a j i) := by
  simp_rw [reserve_sum, serve_sum]
  rw [count_lines A (j := j) hki.symm (fun u v => ∫ x in segment v, draw x u),
    count_lines A (j := j) hki (fun u v => ∫ x in segment u, draw x v)]

end JointEntropy.Grid.MinAxis
