import JointEntropy.Problem
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Function
open scoped Convolution
namespace Teichmuller

variable {n : ℕ} (E : Region n) {κ : Point n → ℝ}

/-- Mollification of a finite-perimeter set on the entire ambient space.
The carrier is only assumed Lebesgue-null-measurable, not bounded. -/
def smoothRegion (E : Region n) (κ : Point n → ℝ) (x : Point n) :=
  ∫ y in E.carrier, κ (x-y)

theorem smoothRegion_nonneg (hk : ∀ z, 0 ≤ κ z) (x : Point n) :
    0 ≤ smoothRegion E κ x :=
  integral_nonneg fun y => hk (x-y)

private theorem carrier_integrable :
    Integrable (E.carrier.indicator (fun _ => (1:ℝ))) volume :=
  (integrable_indicator_iff₀ E.measurable).mpr (integrableOn_const E.finite.ne)

theorem smoothRegion_eq_convolution (κ : Point n → ℝ) :
    smoothRegion E κ =
      (E.carrier.indicator (fun _ => (1:ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ) := by
  funext x
  rw [smoothRegion, convolution_mul, ← integral_indicator₀ E.measurable]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ E.carrier <;> simp [hy]

theorem smoothRegion_contDiff (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    ContDiff ℝ 1 (smoothRegion E κ) := by
  rw [smoothRegion_eq_convolution]
  exact hc.contDiff_convolution_right (n := 1) _ (carrier_integrable E).locallyIntegrable hd

theorem smoothRegion_integrable (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) :
    Integrable (smoothRegion E κ) volume := by
  rw [smoothRegion_eq_convolution]
  exact (carrier_integrable E).integrable_convolution _
    (hd.continuous.integrable_of_hasCompactSupport hc)

theorem smoothRegion_integral (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (hn : (∫ z, κ z) = 1) :
    (∫ x, smoothRegion E κ x) = volume.real E.carrier := by
  rw [smoothRegion_eq_convolution, integral_convolution _ (carrier_integrable E)
      (hd.continuous.integrable_of_hasCompactSupport hc), integral_indicator₀ E.measurable,
      setIntegral_const, hn, smul_eq_mul]
  simp

/-- Differentiation under the convolution integral. -/
theorem smoothRegion_fderiv_apply (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (x v : Point n) :
    fderiv ℝ (smoothRegion E κ) x v = ∫ y in E.carrier, fderiv ℝ κ (x-y) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi := (carrier_integrable E).locallyIntegrable
  have hf := hc.hasFDerivAt_convolution_right L hi hd x
  have hk := (hc.fderiv ℝ).convolutionExists_right (L.precompR (Point n)) hi
    (hd.continuous_fderiv one_ne_zero) x
  rw [smoothRegion_eq_convolution, hf.fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hk, ← integral_indicator₀ E.measurable]
  apply integral_congr_ae
  filter_upwards with y
  change E.carrier.indicator (fun _ => (1:ℝ)) y * fderiv ℝ κ (x-y) v = _
  by_cases hy : y ∈ E.carrier <;> simp [hy]

/-- Integration by parts contributes a minus sign, canceled by differentiating
the reflected translate of the kernel in the test variable y. -/
theorem smoothRegion_derivative (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (i : Fin n) (x : Point n) :
    fderiv ℝ (smoothRegion E κ) x (Pi.single i 1) =
      pairing (E.derivative i) (fun y => κ (x-y)) := by
  have hφ : ContDiff ℝ 1 (fun y => κ (x-y)) :=
    hd.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport (fun y => κ (x-y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  rw [smoothRegion_fderiv_apply E hd hc, E.ibp i _ hφ hcφ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have hf := (hd.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)
  change fderiv ℝ κ (x-y) (Pi.single i 1) =
    -(fderiv ℝ (κ ∘ (fun z => x - id z)) y (Pi.single i 1))
  rw [hf.fderiv]
  simp

theorem smoothRegion_abs_derivative_le (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ)
    (hk : ∀ z, 0 ≤ κ z) (i : Fin n) (x : Point n) :
    |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)| ≤
      ∫ y, κ (x-y) ∂(E.derivative i).totalVariation := by
  have hi (μ : Measure (Point n)) [IsFiniteMeasure μ] :
      Integrable (fun y => κ (x-y)) μ :=
    (hd.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subLeft x))
  rw [smoothRegion_derivative E hd hc, pairing, SignedMeasure.totalVariation,
    integral_add_measure (hi _) (hi _)]
  have hp (μ : Measure (Point n)) : 0 ≤ ∫ y, κ (x-y) ∂μ := integral_nonneg fun _ => hk _
  exact abs_sub_le_iff.mpr ⟨by linarith only [hp (E.derivative i).toJordanDecomposition.negPart],
    by linarith only [hp (E.derivative i).toJordanDecomposition.posPart]⟩

end Teichmuller
