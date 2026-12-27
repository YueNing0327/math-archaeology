import JointEntropy.LongDefs
import JointEntropy.Endpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

/-! The one-coordinate pole cost at a box. The mean has a supporting
line at one whose slope is exactly the endpoint-minus-mean difference. -/
open MeasureTheory Set
namespace Teichmuller

variable {p c u : ℝ}

private theorem pole_slice_continuous (hp : 1 < p) (c : ℝ) :
    Continuous (pole p c 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  unfold pole
  exact (continuous_const.add (continuous_const.mul
    (continuous_id'.abs.rpow_const (fun _ => .inr hp0.le)))).rpow_const
      (fun _ => .inr (by positivity))

private theorem pole_slice_eq (p c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    pole p c 1 x = JointEntropy.endpointWeight p c 1 x := by
  simp only [pole, JointEntropy.endpointWeight, abs_one, abs_of_nonneg hx,
    Real.one_rpow, add_comm]

theorem edgeRate_pos (hp : 1 < p) (hc : 0 < c) : 0 < edgeRate p c := by
  have hcont := pole_slice_continuous hp c
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmono := JointEntropy.endpointWeight_mono hp.le hc.le (zero_le_one : (0:ℝ) ≤ 1)
  have hlt : pole p c 1 0 < pole p c 1 1 := by
    simp only [pole, abs_one, abs_zero, Real.one_rpow, Real.zero_rpow hp0.ne',
      mul_zero, mul_one, add_zero]
    exact Real.one_lt_rpow (by linarith) (by positivity)
  have hle (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : pole p c 1 x ≤ pole p c 1 1 := by
    rw [pole_slice_eq p c hx.1.le, pole_slice_eq p c zero_le_one]
    exact hmono hx.1.le (mem_Ici.mpr zero_le_one) hx.2
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hcont.continuousOn (continuousOn_const (c := pole p c 1 1))
    hle ⟨0, left_mem_Icc.mpr zero_le_one, hlt⟩
  unfold edgeRate
  apply sub_pos.mpr
  simpa [poleMean, intervalIntegral.integral_const] using h

theorem poleMean_convex (hp : 1 < p) (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (poleMean p c) := by
  have hcont (z : ℝ) : Continuous (fun t : ℝ => pole p c 1 (z*t)) :=
    (pole_slice_continuous hp c).comp (continuous_const.mul continuous_id')
  have hw := JointEntropy.endpointWeight_convex hp.le hc.le (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have ha' : Continuous (fun t => a * pole p c 1 (x*t)) := (continuous_const (y := a)).mul (hcont x)
  have hb' : Continuous (fun t => b * pole p c 1 (y*t)) := (continuous_const (y := b)).mul (hcont y)
  simp only [smul_eq_mul, poleMean]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ha'.intervalIntegrable _ _) (hb'.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((hcont _).intervalIntegrable _ _)
    ((ha'.add hb').intervalIntegrable _ _) ?_
  intro t ht
  have ht0 := ht.1
  have hx' := mul_nonneg hx ht0
  have hy' := mul_nonneg hy ht0
  have h := hw.2 (mem_Ici.mpr hx') (mem_Ici.mpr hy') ha hb hab
  rw [pole_slice_eq p c (by positivity : 0 ≤ (a*x+b*y)*t), pole_slice_eq p c hx',
    pole_slice_eq p c hy', add_mul, mul_assoc, mul_assoc b]
  exact h

/-- Pull the box scale outside the average. This identity is valid even
at zero and is differentiated only near one. -/
theorem scale_poleMean (p c u : ℝ) :
    u * poleMean p c u = ∫ t in (0:ℝ)..u, pole p c 1 t := by
  simpa only [poleMean, smul_eq_mul, mul_one, mul_zero] using
    intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) (pole p c 1) u

theorem poleMean_hasDerivAt (hp : 1 < p) :
    HasDerivAt (poleMean p c) (edgeRate p c) 1 := by
  have hc := pole_slice_continuous hp c
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 1)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := hi.div (hasDerivAt_id' (1:ℝ)) (by simp)
  simp only [mul_one, one_pow, div_one, ← scale_poleMean, one_mul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with x hx
  simp [hx]

/-- The supporting line at the unit box, in the ratio of side lengths. -/
theorem pole_support (hp : 1 < p) (hc : 0 < c) (hu : 0 < u) :
    poleMean p c 1 + edgeRate p c * (u-1) ≤ poleMean p c u := by
  have hconv := poleMean_convex hp hc
  have hd := poleMean_hasDerivAt (c := c) hp
  have h₁ : (1:ℝ) ∈ Ici 0 := mem_Ici.mpr zero_le_one
  rcases lt_trichotomy u 1 with h | h | h
  · have hs := hconv.slope_le_of_hasDerivAt (mem_Ici.mpr hu.le) h₁ h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := hconv.le_slope_of_hasDerivAt h₁ (mem_Ici.mpr hu.le) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- The corresponding support in log side lengths, used for cancellation
of balanced row and column sums. -/
theorem pole_log_support (hp : 1 < p) (hc : 0 < c) (hu : 0 < u) :
    poleMean p c 1 + edgeRate p c * Real.log u ≤ poleMean p c u :=
  (add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu)
    (edgeRate_pos hp hc).le) _).trans (pole_support hp hc hu)

end Teichmuller

