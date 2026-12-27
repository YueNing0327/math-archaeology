import JointEntropy.SiteRated
import JointEntropy.SiteRealFence
import JointEntropy.QuartLinks

/-! Two actual simultaneous offers for every row. The positional offer
does not need the first-step scalar condition on p. -/
noncomputable section
open Set MeasureTheory Teichmuller
namespace JointEntropy.Grid.Site

theorem real_position {d m : ℕ} [NeZero d] [NeZero m] {a : Table (d+2)} {p : ℝ}
    (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1))
    (A : Set (Cell (d+1) m)) :
    edgeMean a p (axis k i) (axis k i)*Quart.V A +
      2*marginal a p (axis k i) k*seats (foot A i) +
      ∑ j, marginal a p (axis k i) (Grid.side k i j) * Aprice p A i j ≤
    (m:ℝ)^d * gridCost (tangentFee a p k i) i A := by
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have hl : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (weak_side hp hc (crossIndex k i) A i) hl).trans (real_fence ha hp k i A))
  simp only [cross_marginal ha hp, side_marginal ha hp, edgeMean_eq ha hp,
    mul_add, Finset.mul_sum,selfScale,core,mul_assoc]
  exact le_of_eq (by ring)

variable {m : ℕ} [NeZero m] {a : Table 4} {p : ℝ}
open Quart
def net (p : ℝ) (A : Set (Cell 3 m)) : Table 3 :=
  fun i => i.insertNth 0 (fun j => Aprice p A i j - V A)

omit [NeZero m] in
theorem net_side (p : ℝ) (A : Set (Cell 3 m)) (i : Fin 3) (j : Fin 2) :
    net p A i (i.succAbove j) = Aprice p A i j - V A :=
  Fin.insertNth_apply_succAbove ..

theorem net_row (ha : Positive a) (hp : 1 < p) (k : Fin 4) (A : Set (Cell 3 m)) (i : Fin 3) :
    ∑ j, Q a p k i j * net p A i j ≤ residual a p k A i := by
  have h := real_position ha hp k i A
  have hz : marginal a p (axis k i) (axis k i) = 0 := by simp [marginal]
  have hs := (terminal hp A i).1
  rw [Fin.sum_univ_succAbove _ i,Quart.residual,rowMean_eq ha hp.le,Fin.sum_univ_succAbove _ k]
  rw [Fin.sum_univ_succAbove (fun j => marginal a p (axis k i) (k.succAbove j)) i]
  simp only [net_side,Q,axis,Grid.side,Fin.sum_univ_two] at h hs hz ⊢
  rw [hz]
  linarith only [h,congrArg (fun t => marginal a p (k.succAbove i) k*t) hs]

end JointEntropy.Grid.Site
