import JointEntropy.PentWallBottom
import JointEntropy.PentPoolLimit
/-! Five-dimensional physical row, with any nonnegative stationary multiplier. -/
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Teichmuller Five
variable {d m : ℕ} {p v : ℝ} {a : Table (d+2)}
variable {r U : ℝ} {j l : Fin d}
def hat (a : Table (d+2)) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (j : Fin d) :=
  selfScale a k i p * qHat p (core a k i) ((crossIndex k i).succAbove j)
theorem hat_bounds (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1)) (j : Fin d) :
    hat a p k i j ∈ Icc 0 (marginal a p (axis k i) (Grid.side k i j)) := by
  have h := qHat_bounds hp (show 0 ≤ core a k i from relative_nonneg ha _) ((crossIndex k i).succAbove j)
  have hs : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  rw [side_marginal ha hp]
  exact ⟨mul_nonneg hs h.1,mul_le_mul_of_nonneg_left h.2 hs⟩
variable [NeZero m]
theorem row_le (ha : Positive a) (hp : 1 < p) (hn : Normal p) (hr : 0 ≤ r)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    r*edgeMean a p (axis k i) (axis k i)*Quart.V A +
      2*(r*marginal a p (axis k i) k)*seats (foot A i) +
      ∑ j, (r*marginal a p (axis k i) (Grid.side k i j)*position (foot A i) j -
        r*hat a p k i j*PentProjection.angular p A i j) ≤ r*first a p k i A := by
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have lim : Limit p := fun hm hs hI he => PentProjection.angle_limit hp hm hs hI he
  have h := mul_le_mul_of_nonneg_left (strong_side hp lim hn hc (crossIndex k i) A i)
    (mul_nonneg hr (show 0 ≤ selfScale a k i p from Real.rpow_nonneg (ha _ _).le _))
  simp only [first,hat,cross_marginal ha hp,side_marginal ha hp,edgeMean_eq ha hp,core,selfScale,
    mul_add,Finset.mul_sum,mul_sub,mul_assoc] at h ⊢
  exact le_trans (le_of_eq (by ring)) h
theorem real_weighted [NeZero d] (ha : Positive a) (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r)
    (k : Fin (d+2)) (i b : Fin (d+1)) (j : Fin d) (hb : b.succAbove j = i) (A : Set (Cell (d+1) m)) :
    v*(r*Z a p k i (second A i)) +
      (r*selfScale a k i p)/gamma p*dualGain (gamma p) v*PentProjection.angular p A b j ≤
      r*cost a p k i A - r*first a p k i A := by
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (real ha hp hv k i b j hb A) hr]
def walls (ha : Positive a) (hp : 1 < p) (hr : 0 ≤ r) (k : Fin (d+2)) (i : Fin (d+1))
    (hjl : j ≠ l) (hU : 0 < U) (hQ : U ≤ r*marginal a p (axis k i) (Grid.side k i j)) :
    Walls (Set (Cell d m)) where
  Q := r*marginal a p (axis k i) (Grid.side k i j)
  U := U
  J := r*marginal a p (axis k i) (Grid.side k i l)
  C E := position E j
  D E := position E l
  Z E := r*Z a p k i E
  Upos := hU
  Ule := hQ
  Jnonneg := mul_nonneg hr (marginal_nonneg ha hp.le _ _)
  Cnonneg E := PentCapacity.pos_nn E j
  Dnonneg E := PentCapacity.pos_nn E l
  full E := full ha hp hr k i hjl E
theorem capacity_test (ha : Positive a) (hp : 1 < p) (hu : p ≤ 9.411) (hr : 0 < r)
    (k : Fin (d+2)) (i : Fin (d+1)) (hjl : j ≠ l) (hU : 0 < U)
    (hQ : U ≤ r*marginal a p (axis k i) (Grid.side k i j)) {β : ℝ} (hβ : 0 ≤ β) (E : Set (Cell d m)) :
    let w := walls (m := m) ha hp hr.le k i hjl hU hQ
    let T := r*unitPrice a p k i j
    let W := r*unitPrice a p k i l
    β*w.Q*w.C E + w.J*w.D E ≤ PentCapacity.M (β*(w.Q/T)) (w.J/W) * w.Z E := by
  intro w T W
  have hT : 0 < T := mul_pos hr (Real.rpow_pos_of_pos (ha _ _) _)
  have hW : 0 < W := mul_pos hr (Real.rpow_pos_of_pos (ha _ _) _)
  have hf := mul_nonneg hβ (div_nonneg (show 0 ≤ w.Q from (hU.trans_le hQ).le) hT.le)
  have hg := div_nonneg w.Jnonneg hW.le
  have h := capacity_weighted ha hp hu hr.le k i hjl hf hg E
  rw [mul_assoc β (w.Q/T),div_mul_cancel₀ w.Q hT.ne',div_mul_cancel₀ w.J hW.ne'] at h
  exact h
end JointEntropy.Grid.PentWall
