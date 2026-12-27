import JointEntropy.Problem
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
namespace Teichmuller

/-- On an axis-parallel line, the velocity is exactly the coordinate vector
used in the definition of the distributional derivative. -/
theorem hasDerivAt_insert {n : ℕ} (i : Fin (n+1)) (x : Point n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (i.insertNth r x : Point (n+1))) (Pi.single i 1) t := by
  rw [hasDerivAt_pi, Fin.forall_iff_succAbove i]
  constructor
  · simpa only [Fin.insertNth_apply_same, Pi.single_eq_same] using hasDerivAt_id' t
  · intro j
    simpa only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (i.succAbove_ne j)] using
      hasDerivAt_const t (x j)

/-- Integration by parts on an individual open coordinate fiber. -/
theorem integral_insert_deriv {n : ℕ} {φ : Point (n+1) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin (n+1)) (x : Point n) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioo a b, fderiv ℝ φ (i.insertNth t x) (Pi.single i 1)) =
      φ (i.insertNth b x) - φ (i.insertNth a x) := by
  let line : ℝ → Point (n+1) := fun t => i.insertNth t x
  have hc : Continuous line := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_insert i x t).continuousAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ ∘ line) ?_ ?_
  · intro t _
    exact ((hφ.differentiable one_ne_zero) (line t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insert i x t)
  · exact (((hφ.continuous_fderiv one_ne_zero).comp hc).clm_apply
      (continuous_const (y := Pi.single i (1:ℝ)))).intervalIntegrable (μ := volume) a b

end Teichmuller
