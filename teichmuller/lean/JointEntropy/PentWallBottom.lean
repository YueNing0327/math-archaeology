import JointEntropy.PentWallReal
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Teichmuller Five
variable {d m : ℕ} {p v : ℝ} {a : Table (d+2)}
variable {j l : Fin d} {r f g : ℝ}
def unitPrice (a : Table (d+2)) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (j : Fin d) :=
  (a (axis k i) (Grid.side k i j))^(1/p)
theorem Z_eq (ha : Positive a) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (E : Set (Cell d m)) :
    Z a p k i E = weightSum (fun x => avg x (fun y => tangentFee a p k i (i.insertNth 0 y))) E := by
  rw [Z,seatsPay,weightSum_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (y : Pt (d+1)) : tab p (core a k i) (∅ : Set (Fin m)) y 1 = rootCost p (core a k i) 0 y := by
    simp [tab,Site.join]
  simp only [avg,blank,he,
    tangent_normalize ha p k i (le_refl 0),integral_const_mul]
theorem pair (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1)) (hjl : j ≠ l)
    (y : Pt d) (hy : y ∈ unit d) :
    ((unitPrice a p k i j*y j)^p + (unitPrice a p k i l*y l)^p)^(1/p) ≤ tangentFee a p k i (i.insertNth 0 y) := by
  let x : Pt (d+2) := k.insertNth 1 (i.insertNth 0 y)
  have he (s : Fin d) : x (Grid.side k i s) = y s := by simp [x,Grid.side]
  have hn : Grid.side k i j ≠ Grid.side k i l := fun h => hjl
    (i.succAbove_right_injective (k.succAbove_right_injective h))
  have hc : 0 ≤ a (axis k i) := fun _ => (ha _ _).le
  have h := PentCapacity.pair_root hc hn hp 0 le_rfl x
    (by rw [he]; exact (hy j (mem_univ _)).1.le) (by rw [he];exact (hy l (mem_univ _)).1.le)
  rw [he,he,rootCost,Real.zero_rpow (zero_lt_one.trans hp).ne',zero_add] at h
  exact h
variable [NeZero m]
theorem capacity_weighted (ha : Positive a) (hp : 1 < p) (hu : p ≤ 9.411) (hr : 0 ≤ r)
    (k : Fin (d+2)) (i : Fin (d+1)) (hjl : j ≠ l) (hf : 0 ≤ f) (hg : 0 ≤ g) (E : Set (Cell d m)) :
    f*(r*unitPrice a p k i j)*position E j + g*(r*unitPrice a p k i l)*position E l ≤
      PentCapacity.M f g * (r*Z a p k i E) := by
  have hT (s) : 0 < unitPrice a p k i s := Real.rpow_pos_of_pos (ha _ _) _
  have hw : Continuous (fun y : Pt d => tangentFee a p k i (i.insertNth 0 y)) :=
    (tangentFee_continuous a hp.le k i).comp (continuous_const.finInsertNth i continuous_id')
  have h := PentCapacity.capacity E hjl (hT j) (hT l) hp hu hf hg hw (pair ha hp k i hjl)
  rw [Z_eq ha]
  linarith only [mul_le_mul_of_nonneg_left h hr]
theorem full_all (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1)) (E : Set (Cell d m)) :
    ∑ j, marginal a p (axis k i) (Grid.side k i j)*position E j ≤ Z a p k i E := by
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have h := empty_side hp hc (crossIndex k i) E
  have h0 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (qMean_pos p hc (crossIndex k i))) (seats_nonneg E)
  have h1 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h0).trans h)
    (show 0 ≤ selfScale a k i p from Real.rpow_nonneg (ha _ _).le _)
  simpa only [Z,side_marginal ha hp,Finset.mul_sum,mul_assoc] using h1
theorem full (ha : Positive a) (hp : 1 < p) (hr : 0 ≤ r) (k : Fin (d+2)) (i : Fin (d+1))
    (hjl : j ≠ l) (E : Set (Cell d m)) :
    r*marginal a p (axis k i) (Grid.side k i j)*position E j +
    r*marginal a p (axis k i) (Grid.side k i l)*position E l ≤ r*Z a p k i E := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {j,l}) (t := Finset.univ)
    (f := fun t => marginal a p (axis k i) (Grid.side k i t)*position E t) (Finset.subset_univ _)
    (fun t _ _ => mul_nonneg (marginal_nonneg ha hp.le _ _) (PentCapacity.pos_nn E t))
  rw [Finset.sum_pair hjl] at h
  rw [mul_assoc,mul_assoc r,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (full_all ha hp k i E)) hr
end JointEntropy.Grid.PentWall
