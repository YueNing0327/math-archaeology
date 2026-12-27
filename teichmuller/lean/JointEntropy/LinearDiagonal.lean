import JointEntropy.LinearDefs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The diagonal charge comes from integrating by parts against the
coordinate itself. No assumption of a box or a centered section is used. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Teichmuller

theorem linear_diagonal {n : ℕ} {u : Point n → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) (i : Fin n) :
    (∫⁻ x, ENNReal.ofReal (u x)) ≤
      ∫⁻ x, ENNReal.ofReal (|x i| * |fderiv ℝ u x (Pi.single i 1)|) := by
  let P : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let v : Point n := Pi.single i 1
  have hP (x : Point n) : fderiv ℝ P x v = 1 := by
    rw [P.fderiv]
    simp [P, v]
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hi₁ : Integrable (fun x => fderiv ℝ P x v * u x) volume := by
    simpa only [hP, one_mul] using hi
  have hd' : Continuous (fun x => fderiv ℝ u x v) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₂ : Integrable (fun x => P x * fderiv ℝ u x v) volume :=
    (P.continuous.mul hd').integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).mul_left (f := P))
  have hi₃ : Integrable (fun x => P x * u x) volume :=
    (P.continuous.mul hd.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := P))
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₃
    (fun x _ => P.differentiableAt) (fun x _ => hd.differentiable one_ne_zero x)
  simp only [hP, one_mul] at heq
  change (∫⁻ x, ENNReal.ofReal (u x)) ≤ ∫⁻ x, ENNReal.ofReal (|P x| * |fderiv ℝ u x v|)
  simp_rw [← abs_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hu),
    ← ofReal_integral_eq_lintegral_ofReal hi₂.abs (.of_forall fun x => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ abs_integral_le_integral_abs
  rw [heq, abs_neg, abs_of_nonneg (integral_nonneg hu)]

end Teichmuller
