import JointEntropy.StableDefs
import JointEntropy.StableKernel

/-! Recover a finite fractional moment from the positive Laplace defect.
The integrable quantity supplied is the averaged defect, not a moment of X. -/
open Set MeasureTheory Function
namespace Teichmuller.Mix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {a : ℝ}

/-- Nonnegativity lets us identify the inner integral of the norm with
the given integrable function. For each fixed positive t, the section
is bounded by a constant depending only on t. -/
theorem wave_product_integrable [IsFiniteMeasure μ] (hm : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hi : IntegrableOn (fun t : ℝ => (∫ x, wave (t*X x) ∂μ)*t^(-a-1)) (Ioi 0)) :
    Integrable (uncurry fun (t : ℝ) (x : Ω) => wave (t*X x)*t^(-a-1))
      ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
  let F := fun (t : ℝ) (x : Ω) => wave (t*X x)*t^(-a-1)
  have hF : Measurable (uncurry F) :=
    (measurable_const.sub (measurable_fst.mul (hm.comp measurable_snd)).neg.exp).mul
      (measurable_fst.pow_const (-a-1))
  have hb (t : ℝ) (ht : 0 < t) (x : Ω) : F t x ∈ Icc 0 (t^(-a-1)) := by
    have hpow := Real.rpow_nonneg ht.le (-a-1)
    have hw := wave_bounds (mul_nonneg ht.le (hx x))
    exact ⟨mul_nonneg hw.1 hpow, mul_le_of_le_one_left hpow (hw.2.trans (min_le_left _ _))⟩
  refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmt : Measurable (F t) :=
      (measurable_const.sub (measurable_const.mul hm).neg.exp).mul measurable_const
    change Integrable (F t) μ
    refine (integrable_const (t^(-a-1))).mono' hmt.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hb t ht x).1]
    exact (hb t ht x).2
  · refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (∫ x, wave (t*X x) ∂μ)*t^(-a-1) = ∫ x, ‖F t x‖ ∂μ
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg (hb t ht x).1).symm)

/-- Laplace representation of the fractional moment. No integrability
of the random variable, or of its fractional power, is assumed. -/
theorem laplace_moment [IsProbabilityMeasure μ] (ha : 0 < a) (ha1 : a < 1)
    (hm : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hi : IntegrableOn (fun t : ℝ => (∫ x, wave (t*X x) ∂μ)*t^(-a-1)) (Ioi 0)) :
    Integrable (fun x => (X x)^a) μ ∧
      (∫ x, (X x)^a ∂μ)*moment a 1 =
        ∫ t in Ioi (0:ℝ), (∫ x, wave (t*X x) ∂μ)*t^(-a-1) := by
  let F := fun (t : ℝ) (x : Ω) => wave (t*X x)*t^(-a-1)
  have hprod := wave_product_integrable hm hx hi
  have hxF (x : Ω) : (∫ t in Ioi (0:ℝ), F t x) = (X x)^a * moment a 1 := by
    simpa only [Real.rpow_one, div_one, mul_comm (X x), F] using
      moment_scale ha ha1 (hx x)
  constructor
  · refine (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (moment_pos ha ha1).ne')
      (fun x => (X x)^a)).mp ?_
    exact hprod.integral_prod_right.congr (.of_forall hxF)
  · rw [← integral_mul_const]
    calc
      _ = ∫ x, (∫ t in Ioi (0:ℝ), F t x) ∂μ :=
        integral_congr_ae (.of_forall fun x => (hxF x).symm)
      _ = ∫ t in Ioi (0:ℝ), ∫ x, F t x ∂μ := (integral_integral_swap hprod).symm
      _ = _ := integral_congr_ae (.of_forall fun t =>
        integral_mul_const (t^(-a-1)) (fun x => wave (t*X x)))

end Teichmuller.Mix
