import JointEntropy.Mollify
import JointEntropy.Weights
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! A single mollifier, shared across all directions. First prove a comparison
for continuous prices under a positive convolution kernel. Applied to each
derivative measure, the loss is controlled by its (unweighted) variation
mass times the kernel radius and the actual row norm constant. -/
noncomputable section
open MeasureTheory Set Function Filter
namespace Teichmuller

variable {n : ℕ} {κ : Point n → ℝ} {μ : Measure (Point n)} [IsFiniteMeasure μ]

private theorem translated_kernel_integrable
    (hd : Continuous κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1)
    {h : Point n → ℝ} (hh : Continuous h) (hi : Integrable h μ) :
    Integrable (uncurry (fun x y => κ (x-y) * h y)) (volume.prod μ) := by
  have hκ : Integrable κ volume := hd.integrable_of_hasCompactSupport hc
  have hm : Continuous (uncurry (fun x y => κ (x-y) * h y)) :=
    (hd.comp (continuous_fst.sub continuous_snd)).mul (hh.comp continuous_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact .of_forall fun y => (hκ.comp_sub_right y).mul_const (h y)
  · apply hi.norm.congr
    filter_upwards with y
    change ‖h y‖ = ∫ x, ‖κ (x-y) * h y‖
    have hpos (x : Point n) : ‖κ (x-y)‖ = κ (x-y) :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hk _))
    simp_rw [norm_mul, hpos]
    rw [integral_mul_const, integral_sub_right_eq_self, hn, one_mul]

/-- If f is bounded by smoothing μ and g(x) ≤ h(y) whenever the kernel
connects y to x, the entire g-weighted mass of f is controlled by ∫h dμ. -/
theorem weighted_smoothing_comparison
    (hd : Continuous κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1)
    {f g h : Point n → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hdom : ∀ x, f x ≤ ∫ y, κ (x-y) ∂μ)
    (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x)
    (hh : Continuous h) (hi : Integrable h μ)
    (hcomp : ∀ x y, x-y ∈ support κ → g x ≤ h y) :
    Integrable (fun x => g x * f x) volume ∧
      (∫ x, g x * f x) ≤ ∫ y, h y ∂μ := by
  have hprod := translated_kernel_integrable hd hc hk hn hh hi
  have hplain : Integrable (uncurry (fun x y => κ (x-y))) (volume.prod μ) := by
    simpa only [mul_one] using
      translated_kernel_integrable hd hc hk hn continuous_const (integrable_const (μ := μ) (1:ℝ))
  have hle : ∀ᵐ x ∂volume, g x * f x ≤ ∫ y, κ (x-y) * h y ∂μ := by
    filter_upwards [hprod.prod_right_ae, hplain.prod_right_ae] with x hx hx'
    refine (mul_le_mul_of_nonneg_left (hdom x) (hg₀ x)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hx'.const_mul (g x)) hx (fun y => ?_)
    change g x * κ (x-y) ≤ κ (x-y) * h y
    by_cases hzero : κ (x-y) = 0
    · simp [hzero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hcomp x y hzero) (hk _)
  have hfin : Integrable (fun x => g x * f x) volume :=
    hprod.integral_prod_left.mono_nonneg (hg.mul hf).aestronglyMeasurable
      (.of_forall fun x => mul_nonneg (hg₀ x) (hf₀ x)) hle
  refine ⟨hfin, (integral_mono_ae hfin hprod.integral_prod_left hle).trans_eq ?_⟩
  change (∫ x, ∫ y, κ (x-y) * h y ∂μ) = _
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const, integral_sub_right_eq_self, hn, one_mul]

variable (E : Region n) {a : Table n} {p ε : ℝ}

private theorem smoothRegion_abs_derivative_continuous
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (i : Fin n) :
    Continuous (fun x => |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) :=
  (((smoothRegion_contDiff E hd hc).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).abs

theorem smoothRegion_abs_derivative_control
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1) (i : Fin n) :
    Integrable (fun x => |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) volume ∧
    (∫ x, |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) ≤
      (E.derivative i).totalVariation.real univ := by
  have h := weighted_smoothing_comparison hd.continuous hc hk hn
    (smoothRegion_abs_derivative_continuous E hd hc i) (fun _ => abs_nonneg _)
    (smoothRegion_abs_derivative_le E hd hc hk i) (g := fun _ => 1) continuous_const
    (fun _ => zero_le_one) (h := fun _ => 1) continuous_const (integrable_const _)
    (fun _ _ _ => le_rfl)
  simpa using h

theorem smoothRegion_abs_derivative_integrable
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1) (i : Fin n) :
    Integrable (fun x => |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) volume :=
  (smoothRegion_abs_derivative_control E hd hc hk hn i).1

/-- Local row-price change, with the sup norm on the ambient product. -/
theorem weight_shift_bound (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n)
    {x y : Point n} (hxy : ‖x-y‖ ≤ ε) :
    weight a p i x ≤ weight a p i y + ε * (∑ j, a i j)^(1/p) := by
  have hsum : 0 ≤ ∑ j, a i j := Finset.sum_nonneg fun j _ => ha i j
  have h := weight_add_le ha hp i (x-y) y
  rw [sub_add_cancel] at h
  have h' := (weight_le_norm ha hp i (x-y)).trans
    (mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hsum _))
  linarith only [h, h']

/-- Integrability and upper bound together. The variation mass is finite
for every Region; the first moment is needed for the original weight. -/
theorem smoothRegion_weight_control
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1) (hs : support κ ⊆ Metric.ball (0 : Point n) ε)
    (hE : E.FiniteMoment) (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) :
    Integrable (fun x => weight a p i x * |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|)
      volume ∧
    (∫ x, weight a p i x * |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) ≤
      (∫ x, weight a p i x ∂(E.derivative i).totalVariation) +
        ε * (∑ j, a i j)^(1/p) * (E.derivative i).totalVariation.real univ := by
  let C := ε * (∑ j, a i j)^(1/p)
  have hhi := hE.weight_integrable ha hp i
  have hw := weight_continuous a hp i
  have h := weighted_smoothing_comparison hd.continuous hc hk hn
    (smoothRegion_abs_derivative_continuous E hd hc i) (fun _ => abs_nonneg _)
    (smoothRegion_abs_derivative_le E hd hc hk i) hw (weight_nonneg ha p i)
    (h := fun y => weight a p i y + C) (hw.add continuous_const)
    (hhi.add (integrable_const C)) (fun x y hmem =>
      weight_shift_bound ha hp i (x := x) (y := y)
        (by simpa using (Metric.mem_ball.mp (hs hmem)).le))
  rw [integral_add hhi (integrable_const C), integral_const, smul_eq_mul, mul_comm _ C] at h
  exact h

theorem smoothRegion_weight_integrable
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1) (_hε : 0 < ε) (hs : support κ ⊆ Metric.ball (0 : Point n) ε)
    (hE : E.FiniteMoment) (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) :
    Integrable (fun x => weight a p i x * |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|)
      volume :=
  (smoothRegion_weight_control E hd hc hk hn hs hE ha hp i).1

theorem smoothRegion_weight_bound
    (hd : ContDiff ℝ 1 κ) (hc : HasCompactSupport κ) (hk : ∀ z, 0 ≤ κ z)
    (hn : (∫ z, κ z) = 1) (_hε : 0 < ε) (hs : support κ ⊆ Metric.ball (0 : Point n) ε)
    (hE : E.FiniteMoment) (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) :
    (∫ x, weight a p i x * |fderiv ℝ (smoothRegion E κ) x (Pi.single i 1)|) ≤
      (∫ x, weight a p i x ∂(E.derivative i).totalVariation) +
        ε * (∑ j, a i j)^(1/p) * (E.derivative i).totalVariation.real univ :=
  (smoothRegion_weight_control E hd hc hk hn hs hE ha hp i).2

end Teichmuller

