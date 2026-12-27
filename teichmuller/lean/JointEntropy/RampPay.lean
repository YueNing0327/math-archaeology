import JointEntropy.RampRoot
import JointEntropy.RampPaySum
import JointEntropy.RampMass
import JointEntropy.RampBoxDerivative

/-! Receipts for all the clipped cells, including cells with simultaneous
moving sides. The initial active set is fixed; a cell whose height is met
contributes no normal derivative above it. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {p t : ℝ} {i : Fin m}

theorem pay_continuous (hp : 1 < p) (c : Pt d) (D : Set (Cell d m)) (f : Cell d m → ℝ) :
    Continuous (pay p c D f) := by
  unfold pay weightSum
  apply continuous_finsetSum
  intro x _
  by_cases hx : x ∈ D
  · simp only [indicator_of_mem hx]
    have hp₀ := (zero_lt_one.trans hp).le
    refine box_param_continuous x (g := fun s => rootCost p c (min (f x) s)) ?_
    have ht : Continuous (fun z : ℝ × Pt d => min (f x) z.1) :=
      continuous_const.min continuous_fst
    exact ((ht.rpow_const (fun _ => Or.inr hp₀)).add
      ((powerSum_continuous hp c).comp continuous_snd)).rpow_const
        fun _ => Or.inr (div_nonneg zero_le_one hp₀)
  · simp only [indicator_of_notMem hx]
    exact continuous_const

theorem productBox_one (x : Cell d m) : productBox x 1 = box x := by
  have he (j : Fin m) : span j 1 = segment j :=
    inter_eq_self_of_subset_left (segment_sub j)
  simp only [productBox, he, box]

theorem pay_one [NeZero m] (p : ℝ) (c : Pt d) (D : Set (Cell d m)) {f : Cell d m → ℝ}
    (hf1 : ∀ x, f x ≤ 1) : (m:ℝ)^d * pay p c D f 1 = graphPay p c D f := by
  rw [pay, graphPay, weightSum, weightSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, indicator_of_mem hx, productBox_one, min_eq_left (hf1 x), avg_eq_box]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- Even for a zero-dimensional base, the initial payment is zero:
the sole real height is clipped to zero there. -/
theorem pay_at_zero (hp : 1 < p) (c : Pt d) (D : Set (Cell d m)) {f : Cell d m → ℝ}
    (hf : ∀ x, 0 ≤ f x) : pay p c D f 0 = 0 := by
  cases d with
  | zero =>
    have hp₀ := zero_lt_one.trans hp
    have hr : p⁻¹ ≠ 0 := by positivity
    simp [pay, weightSum, indicator_apply, min_eq_right (hf _),
      rootCost, powerSum, Real.zero_rpow hp₀.ne', Real.zero_rpow hr]
  | succ d =>
    have he (x : Cell (d+1) m) : productBox x 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have h := (hy 0 (mem_univ _)).2
      exact h.1.not_ge h.2.le
    simp [pay, weightSum, indicator_apply, he]

theorem pay_deriv {c : Pt (d+1)} (hp : 1 < p) (hc : 0 ≤ c) {f : Cell (d+1) m → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : t ∈ segment i) (hne : ∀ x, f x ≠ t) :
    HasDerivAt (pay p c (active f 0) f)
      (normal p c (active f t) t + ∑ k : Fin (d+1), onWall p c k (onFace f k i) t) t := by
  let G (x : Cell (d+1) m) (s : ℝ) :=
    if 0 < f x then ∫ y in productBox x s, rootCost p c (min (f x) s) y else 0
  let N (x : Cell (d+1) m) :=
    if t < f x then ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t)) else 0
  let W (x : Cell (d+1) m) :=
    if 0 < f x then
      ∑ k : Fin (d+1), if x k = i then
        ∫ u in productBox (fun j => x (k.succAbove j)) t,
          rootCost p c (min (f x) t) (k.insertNth t u)
      else 0
    else 0
  have hG (x : Cell (d+1) m) (_ : x ∈ Finset.univ) :
      HasDerivAt (G x) (N x + W x) t := by
    by_cases hx : 0 < f x
    · simp only [G, W, N, ite_eq_left hx]
      exact root_deriv hp hc x h (hf x) (hne x)
    · have ht : ¬t < f x := fun htx => hx ((segment_sub i h).1.trans htx)
      simp only [G, W, N, ite_eq_right hx, ite_eq_right ht, add_zero]
      exact hasDerivAt_const t (0:ℝ)
  have hG' := HasDerivAt.fun_sum hG
  have hfG : pay p c (active f 0) f = (fun s => ∑ x, G x s) := by
    funext s
    simp only [pay, weightSum, G, active, indicator_apply, mem_ofPred_eq]
  have hfN : normal p c (active f t) t = ∑ x, N x := by
    simp only [normal, weightSum, N, active, indicator_apply, mem_ofPred_eq]
  have hfW : (∑ x, W x) = ∑ k, onWall p c k (onFace f k i) t := wall_sum p c f t i
  rw [Finset.sum_add_distrib, hfW] at hG'
  rw [hfG, hfN]
  exact hG'

end JointEntropy.Grid.Ramp

