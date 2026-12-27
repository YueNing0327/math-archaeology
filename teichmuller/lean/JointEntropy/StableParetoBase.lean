import JointEntropy.StableDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Normalization of the Pareto law on the open ray (1,∞). -/
open Set MeasureTheory
namespace Teichmuller.Mix

theorem pareto_prob {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (pareto θ) := by
  have he : -θ-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul θ
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun x : ℝ => θ*x^(-θ-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hθ.le (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _)
  constructor
  rw [pareto, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow, sub_add_cancel,
    neg_div_neg_eq, mul_one_div, div_self hθ.ne', ENNReal.ofReal_one]

end Teichmuller.Mix
