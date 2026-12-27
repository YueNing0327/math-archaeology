import JointEntropy.LinearDefs
import JointEntropy.Width
import JointEntropy.LinearProject
import JointEntropy.LinearVariation
import JointEntropy.LinearLayer
import JointEntropy.LinearDiagonal
import JointEntropy.FromSmooth
import JointEntropy.BestBox
import JointEntropy.LinearBox
import JointEntropy.LinearWeight
import Mathlib.MeasureTheory.Integral.Layercake

/-! The linear endpoint of the full-dimensional problem.
For every positive level of a nonnegative compact C¹ test, each point
of the open level set determines a genuine box of positive widths.
Integrate its lower bound over the level set, then over the levels.
All charges remain extended nonnegative numbers until the final
sum is identified with the integrable weighted gradient. -/

open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {a : Table n} {C : ℝ} {u : Point n → ℝ}

/-- A diagonal coefficient is charged once per unit of volume. -/
theorem diagonal_layer_eq (hd : Continuous u) (hu : ∀ x, 0 ≤ u x) (i : Fin n) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, chargeAt u i i t x) =
      ∫⁻ x, ENNReal.ofReal (u x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (.of_forall hu) hd.measurable.aemeasurable]
  refine lintegral_congr fun t => ?_
  have ho : IsOpen {x | t < u x} := isOpen_lt continuous_const hd
  rw [← lintegral_indicator_one ho.measurableSet]
  refine lintegral_congr fun x => ?_
  by_cases hx : t < u x <;> simp [chargeAt, hx]

private theorem integrate_linear_sum (a : Table n)
    (hd : Continuous u) :
    (∫⁻ t in Ioi (0:ℝ),
      ∑ i, ∑ j, ENNReal.ofReal (a i j) * (∫⁻ x, chargeAt u i j t x)) =
      ∑ i, ∑ j, ENNReal.ofReal (a i j) * (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, chargeAt u i j t x) := by
  have hm := chargeAt_joint hd
  let q (i j : Fin n) (t : ℝ) := ENNReal.ofReal (a i j) * (∫⁻ x, chargeAt u i j t x)
  have hq (i j : Fin n) : Measurable (q i j) :=
    measurable_const.mul (hm i j).lintegral_prod_right
  have hsum (i : Fin n) : Measurable (fun t => ∑ j, q i j t) :=
    Finset.measurable_fun_sum _ (fun j _ => hq i j)
  rw [lintegral_finsetSum _ (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ (fun j _ => hq i j)]
  exact Finset.sum_congr rfl fun j _ =>
    lintegral_const_mul _ (hm i j).lintegral_prod_right

/-- Integrate over levels before passing from local boxes to directional
variations. No division by a possibly vanishing section length is used
outside a strict superlevel set. -/
theorem linear_layers (ha : 0 ≤ a) (hd : Continuous u) (hc : HasCompactSupport u)
    (hu : ∀ x, 0 ≤ u x)
    (hmin : ∀ s : Point n, (∀ i, 0 < s i) → C ≤ linearBox a s) :
    ENNReal.ofReal (C * (∫ x, u x)) ≤
      ∑ i, ∑ j, ENNReal.ofReal (a i j) *
        (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, chargeAt u i j t x) := by
  have hi := hd.integrable_of_hasCompactSupport (μ := volume) hc
  rw [ENNReal.ofReal_mul' (integral_nonneg hu),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hu),
    lintegral_eq_lintegral_meas_lt _ (.of_forall hu) hd.measurable.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← integrate_linear_sum a hd]
  exact setLIntegral_mono' measurableSet_Ioi fun _ ht => linear_layer ha hd hc hmin ht

/-- Each pair of axes is charged at most the corresponding directional
variation, including the diagonal pair. -/
theorem linear_pair (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hu : ∀ x, 0 ≤ u x) (i j : Fin n) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, chargeAt u i j t x) ≤
      ∫⁻ x, ENNReal.ofReal (|x j| * |fderiv ℝ u x (Pi.single i 1)|) := by
  by_cases h : i = j
  · subst j
    rw [diagonal_layer_eq hd.continuous hu]
    exact linear_diagonal hd hc hu i
  refine le_trans ?_ (linear_variation hd hc hu i j h)
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => chargeAt_le_projectedAt h
    (isOpen_lt continuous_const hd.continuous) (widthAt_bounded hc (mem_Ioi.mp ht).le)

/-- The minimum over width vectors bounds every smooth test. -/
theorem linear_smooth (ha : 0 ≤ a)
    (hmin : ∀ s : Point n, (∀ i, 0 < s i) → C ≤ linearBox a s)
    (u : Point n → ℝ) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) :
    C * (∫ x, u x) ≤ ∑ i, ∫ x, weight a 1 i x * |fderiv ℝ u x (Pi.single i 1)| := by
  rw [← ENNReal.ofReal_le_ofReal_iff (linear_weight_nonneg ha), ← linear_weight ha hd hc]
  refine (linear_layers ha hd.continuous hc hu hmin).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_right (linear_pair hd hc hu i j) _

/-- The actual weighted perimeter-to-volume inequality for any region,
including ones of infinite weighted perimeter. -/
theorem linear_cost_lower (ha : Positive a)
    (hmin : ∀ s : Point n, (∀ i, 0 < s i) → C ≤ linearBox a s) (E : Region n) :
    ENNReal.ofReal C ≤ cost a 1 E :=
  from_smooth ha le_rfl (linear_smooth ha.nonneg hmin) E

/-- In every positive dimension, a centered box attains the minimum
over all positive finite-volume finite-perimeter competitors at p = 1. -/
theorem linear_wins {n : ℕ} [NeZero n] : BoxWins n 1 := by
  apply boxWins_of_smooth le_rfl
  intro a ha
  obtain ⟨s, hs, hmin⟩ := linearBox_min ha
  refine ⟨-s, s, fun i => neg_lt_self (hs i), ?_⟩
  rw [rowCharge_sum_one ha.nonneg hs]
  exact linear_smooth ha.nonneg hmin

end Teichmuller

