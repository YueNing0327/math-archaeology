import JointEntropy.PentWallRowsPair
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Five Teichmuller
open PentProjection (primary secondary M C X primary_side secondary_side charge_side charge_nonneg)
variable {m : ℕ} {a : Table 5} {p U K : ℝ} {r : Pt 4}
def hatAt (a : Table 5) (p : ℝ) (k : Fin 5) (i : Fin 4) : Fin 4 → ℝ :=
  i.insertNth 0 (hat a p k i)
theorem hatAt_eq (a : Table 5) (p : ℝ) (k : Fin 5) (i : Fin 4) (j : Fin 3) :
    hatAt a p k i (i.succAbove j) = hat a p k i j := Fin.insertNth_apply_succAbove ..
theorem hatAt_le (ha : Positive a) (hp : 1 < p) (k : Fin 5) (i j : Fin 4) :
    hatAt a p k i j ≤ marginal a p (axis k i) (axis k j) := by
  by_cases h : j = i
  · simp [hatAt,h,marginal]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  rw [hatAt_eq]
  exact (hat_bounds ha hp k i l).2
def balance (a : Table 5) (p : ℝ) (k : Fin 5) (r : Pt 4) (A : Set (Cell 4 m)) (i : Fin 4) :=
  r i*cost a p k i A - r i*first a p k i A
def wallTerm (a : Table 5) (p : ℝ) (k : Fin 5) (r : Pt 4) (A : Set (Cell 4 m)) (i j : Fin 4) :=
  flow a p k r (some i) (some j) * (primary A i j-Quart.V A) -
    r i*hatAt a p k i j*PentProjection.charge p A i j
theorem loose (ha : Positive a) (hp : 1 < p) (hr : ∀ i, 0 < r i)
    (k : Fin 5) (A : Set (Cell 4 m)) (i j : Fin 4) :
    flow a p k r (some i) (some j) * (primary A i j-PentProjection.charge p A i j-Quart.V A) ≤
      wallTerm a p k r A i j := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hatAt_le ha hp k i j) (hr i).le)
    (charge_nonneg hp A i j)
  unfold wallTerm
  rw [flow]
  linarith only [h]
variable [NeZero m]
theorem aggregate (ha : Positive a) (hp : 1 < p) (hn : Normal p) (hr : ∀ i, 0 < r i)
    (k : Fin 5) (A : Set (Cell 4 m)) (i : Fin 4) :
    (∑ j, wallTerm a p k r A i j) + balance a p k r A i ≤ r i*PentFace.residual a p k A i := by
  have h := row_le ha hp hn (hr i).le k i A
  have ht := congrArg (fun z => r i*marginal a p (axis k i) k*z) (Quart.terminal hp A i).1
  have hz : marginal a p (axis k i) (axis k i) = 0 := by simp [marginal]
  rw [Fin.sum_univ_succAbove _ i,PentFace.residual,rowMean_eq ha hp.le,
    Fin.sum_univ_succAbove (marginal a p (axis k i)) k,
    Fin.sum_univ_succAbove (fun j => marginal a p (axis k i) (k.succAbove j)) i]
  simp only [wallTerm,flow,primary_side,charge_side,hatAt,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,Grid.side,axis,balance,cost,Finset.sum_sub_distrib,mul_sub,
    ← Finset.sum_mul] at h hz ht ⊢
  rw [hz,← Finset.mul_sum]
  linarith only [h,ht]
theorem cyclic_row (ha : Positive a) (hp : 1 < p) (hn : Normal p) (hr : ∀ i, 0 < r i)
    (k : Fin 5) (A : Set (Cell 4 m)) (e : Order4) (i : Fin 4) :
    Five.back e (flow a p k r) i * (primary A (e i) (e (i+3)) - PentProjection.charge p A (e i) (e (i+3)) - Quart.V A) +
    Five.jump e (flow a p k r) i * (primary A (e i) (e (i+2)) - PentProjection.charge p A (e i) (e (i+2)) - Quart.V A) +
    forward e (flow a p k r) i * (M A e i - Quart.V A) - r (e i)*hat a p k (e i) (next e i) * X p A e (i+1) +
      balance a p k r A (e i) ≤ r (e i) * PentFace.residual a p k A (e i) := by
  have h := aggregate ha hp hn hr k A (e i)
  rw [← Equiv.sum_comp e,← Equiv.sum_comp (Equiv.addLeft i),Fin.sum_univ_four] at h
  simp only [Equiv.coe_addLeft,add_zero] at h
  have hz : wallTerm a p k r A (e i) (e i) = 0 := by simp [wallTerm,flow,hatAt,marginal]
  have he : wallTerm a p k r A (e i) (e (i+1)) =
      forward e (flow a p k r) i * (M A e i - Quart.V A) - r (e i)*hat a p k (e i) (next e i) * X p A e (i+1) := by
    have hh := hatAt_eq a p k (e i) (next e i)
    rw [next_eq] at hh
    rw [wallTerm,hh,X,add_sub_cancel_right]; rfl
  rw [hz,he] at h
  simp only [Five.back,Five.jump,vertex]
  linarith only [h,loose ha hp hr k A (e i) (e (i+2)),loose ha hp hr k A (e i) (e (i+3))]
end JointEntropy.Grid.PentWall
