import JointEntropy.QuartRow
import JointEntropy.QuartWall
import JointEntropy.QuartNormal
import JointEntropy.QuartLast
import JointEntropy.QuartRoute
import JointEntropy.StableFaces

/-! The second row bound and the two compatible payment systems on the
physical face. All prices are net of the one-volume benchmark. -/
noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart
variable {m : ℕ} [NeZero m] {a : Table 4} {p : ℝ}

def Q (a : Table 4) (p : ℝ) (k : Fin 4) : Table 3 :=
  fun i j => marginal a p (axis k i) (axis k j)

def residual (a : Table 4) (p : ℝ) (k : Fin 4) (A : Set (Cell 3 m)) (i : Fin 3) :=
  (m:ℝ)^2 * gridCost (tangentFee a p k i) i A -
    V A*rowMean a p (axis k i) - marginal a p (axis k i) k*(V A+pi₁ A i)

def price (p : ℝ) (A : Set (Cell 3 m)) : Table 3 :=
  fun i => i.insertNth 0 (fun j => C p A i j - V A)

omit [NeZero m] in
theorem price_side (p : ℝ) (A : Set (Cell 3 m)) (i : Fin 3) (j : Fin 2) :
    price p A i (i.succAbove j) = C p A i j - V A :=
  Fin.insertNth_apply_succAbove ..

theorem real_row (ha : Positive a) (hp : 1 < p) (k : Fin 4) (A : Set (Cell 3 m)) (i : Fin 3) :
    ∑ j, Q a p k i j * price p A i j ≤ residual a p k A i := by
  have h := (row ha hp k i A).trans (wall ha hp k i A)
  simp only [paper,volume_eq] at h
  have hz : marginal a p (axis k i) (axis k i) = 0 := by simp [marginal]
  have hs := (terminal hp A i).1
  have he := mul_nonneg (marginal_nonneg ha hp.le (axis k i) k)
    (seats_nonneg (badBase (tracks A i)))
  rw [Fin.sum_univ_succAbove _ i,residual,rowMean_eq ha hp.le,Fin.sum_univ_succAbove _ k]
  rw [Fin.sum_univ_succAbove (fun j => marginal a p (axis k i) (k.succAbove j)) i]
  simp only [price_side,Q,C,axis,side,Fin.sum_univ_two] at h hs hz he ⊢
  rw [hz]
  linarith only [h,he,congrArg (fun t => marginal a p (k.succAbove i) k*t) hs]

end JointEntropy.Grid.Quart
