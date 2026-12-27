import JointEntropy.LogRow
import JointEntropy.EdgeMean
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiate the row average in logarithmic coordinates. Convexity
bounds both one-sided secants by the fixed secants at −1 and 1, so the
bound used to pass the derivative through the integral is integrable. -/

open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller

theorem convex_integral_deriv_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ → ℝ} {g : X → ℝ} (hi : ∀ t, Integrable (fun x => f x t) μ)
    (hc : ∀ x, ConvexOn ℝ univ (f x)) (hd : ∀ᵐ x ∂μ, HasDerivAt (f x) (g x) 0) :
    HasDerivAt (fun t => ∫ x, f x t ∂μ) (∫ x, g x ∂μ) 0 := by
  let S (t : ℝ) (x : X) := slope (f x) 0 t
  have hS (t : ℝ) : Integrable (S t) μ := by
    simp only [S, slope_fun_def_field]
    exact ((hi t).sub (hi 0)).div_const _
  have he : slope (fun t => ∫ x, f x t ∂μ) 0 = fun t => ∫ x, S t x ∂μ := by
    funext t
    simp only [S, slope_fun_def_field, integral_div, integral_sub (hi t) (hi 0)]
  rw [hasDerivAt_iff_tendsto_slope, he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |S (-1) x| + |S 1 x|) (.of_forall fun t => (hS t).aestronglyMeasurable)
    ?_ ((hS (-1)).abs.add (hS 1).abs) ?_
  · have hball : Icc (-1:ℝ) 1 ∈ 𝓝[≠] (0:ℝ) :=
      nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) zero_lt_one)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht hne
    filter_upwards with x
    have hmono := (hc x).slope_mono (mem_univ 0)
    have ht' : t ∈ univ \ {(0:ℝ)} := ⟨mem_univ _, hne⟩
    have hl : S (-1) x ≤ S t x := hmono (by norm_num) ht' ht.1
    have hr : S t x ≤ S 1 x := hmono ht' (by norm_num) ht.2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith only [hl, neg_le_abs (S (-1) x), abs_nonneg (S 1 x)]
    · linarith only [hr, le_abs_self (S 1 x), abs_nonneg (S (-1) x)]
  · filter_upwards [hd] with x hx using hx.tendsto_slope

variable {n : ℕ} {a : Table n} {p : ℝ}

theorem logRow_face_integrable (a : Table n) (hp : 1 ≤ p) (i : Fin n) (d : Point n) (t : ℝ) :
    Integrable (fun x => logRow a p i d x t) (boxFace (-1) 1 i 1) := by
  refine boxFace_continuous_integrable ?_ i (by change (1:ℝ) ∈ Icc (-1) 1; norm_num)
  exact (weight_continuous a hp i).comp
    (show Continuous (fun x : Point n => fun j => Real.exp (t*(d j-d i))*x j) by fun_prop)

/-- The derivative is the signed marginal flow out of row i. -/
theorem logAverage_deriv (ha : Positive a) (hp : 1 ≤ p) (i : Fin n) (d : Point n) :
    HasDerivAt (fun t => faceAvg (-1) 1 i 1 (fun x => logRow a p i d x t))
      (∑ j, marginal a p i j * (d j-d i)) 0 := by
  have hd : ∀ᵐ x ∂boxFace (-1) 1 i 1,
      HasDerivAt (logRow a p i d x) (logSlope a p i d x) 0 :=
    (boxFace_ae_eq (-1) 1 i 1).mono (logRow_deriv ha hp i d)
  rw [← logSlope_avg ha hp i d]
  exact (convex_integral_deriv_zero (logRow_face_integrable a hp i d)
    (logRow_convex ha hp i d) hd).div_const _

end Teichmuller

