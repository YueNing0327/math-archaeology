import JointEntropy.PentNormal
import JointEntropy.PentCut
import JointEntropy.SitePhysical
open Set Teichmuller
namespace JointEntropy.Grid.PentFace
open Quart
variable {m : ℕ} [NeZero m] {a : Table 5} {p : ℝ}
theorem price_row (ha : Positive a) (hp : 1 < p) (k : Fin 5) (A : Set (Cell 4 m)) (i : Fin 4) :
    ∑ j, marginal a p (axis k i) (axis k j) * Pent.price p A i j ≤ residual a p k A i := by
  have h := (row ha hp k i A).trans (wall ha hp k i A)
  simp only [paper,volume_eq] at h
  have hz : marginal a p (axis k i) (axis k i) = 0 := by simp [marginal]
  have hs := (terminal hp A i).1
  have he := mul_nonneg (marginal_nonneg ha hp.le (axis k i) k)
    (seats_nonneg (badBase (tracks A i)))
  rw [Fin.sum_univ_succAbove _ i,residual,rowMean_eq ha hp.le,Fin.sum_univ_succAbove _ k]
  rw [Fin.sum_univ_succAbove (fun j => marginal a p (axis k i) (k.succAbove j)) i]
  simp only [Pent.price_side,C,axis,side,Fin.sum_univ_three] at h hs hz he ⊢
  rw [hz]
  linarith only [h,he,congrArg (fun t => marginal a p (k.succAbove i) k*t) hs]


theorem net_row (ha : Positive a) (hp : 1 < p) (k : Fin 5) (A : Set (Cell 4 m)) (i : Fin 4) :
    ∑ j, marginal a p (axis k i) (axis k j) * Pent.net p A i j ≤ residual a p k A i := by
  have h := Site.real_position ha hp k i A
  have hz : marginal a p (axis k i) (axis k i) = 0 := by simp [marginal]
  have hs := (terminal hp A i).1
  rw [Fin.sum_univ_succAbove _ i,residual,rowMean_eq ha hp.le,Fin.sum_univ_succAbove _ k]
  rw [Fin.sum_univ_succAbove (fun j => marginal a p (axis k i) (k.succAbove j)) i]
  simp only [Pent.net_side,axis,Grid.side,Fin.sum_univ_three] at h hs hz ⊢
  rw [hz]
  linarith only [h,congrArg (fun t => marginal a p (k.succAbove i) k*t) hs]


end JointEntropy.Grid.PentFace
