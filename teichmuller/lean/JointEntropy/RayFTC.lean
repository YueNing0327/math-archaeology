import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller

/-- Weighted variation on a positive ray, including a possible corner of the
weight at zero. No derivative of the weight at the left endpoint is used. -/
theorem ray_ftc {w v D U : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hw : Continuous w) (hv : Continuous v) (hs : HasCompactSupport v)
    (hw0 : ∀ x, 0 ≤ w x) (hdw : ∀ t, 0 < t → HasDerivAt w (D t) t)
    (hdv : ∀ t, HasDerivAt v (U t) t)
    (hi : Integrable (fun t => D t * v t) volume)
    (hj : Integrable (fun t => w t * |U t|) volume) :
    w r * v r + (∫ t in Ioi r, D t * v t) ≤ ∫ t in Ioi r, w t * |U t| := by
  have hm : Measurable U := by
    rw [show U = deriv v by funext x; exact (hdv x).deriv.symm]
    exact measurable_deriv v
  have hj' : Integrable (fun t => w t * U t) volume := by
    refine hj.mono (hw.measurable.mul hm).aestronglyMeasurable (.of_forall fun t => ?_)
    simp [Real.norm_eq_abs]
  have ht : Tendsto (fun t => w t * v t) atTop (𝓝 0) := by
    have hs' : HasCompactSupport (fun t => w t * v t) := hs.mul_left (f := w)
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hs'
    exact (hs'.filter_mono atTop_le_cocompact).tendsto
  have hd (t : ℝ) (h : t ∈ Ioi r) :
      HasDerivAt (fun x => w x * v x) (D t * v t + w t * U t) t :=
    (hdw t (hr.trans_lt h)).mul (hdv t)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hw.mul hv).continuousWithinAt hd (hi.add hj').integrableOn ht
  rw [integral_add hi.integrableOn hj'.integrableOn, Pi.mul_apply] at he
  have hb : (∫ t in Ioi r, -(w t * U t)) ≤ ∫ t in Ioi r, w t * |U t| := by
    refine integral_mono hj'.neg.integrableOn hj.integrableOn fun t => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw0 t)
  rw [integral_neg] at hb
  linarith only [he, hb]

end Teichmuller
