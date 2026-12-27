import JointEntropy.Second
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Scaling the second-layer estimate to the exponent windows of eight.md and seven-next.md.
The quotient of the height-only kernel by p-1 decreases with p. -/

open MeasureTheory
namespace JointEntropy
variable {q p r : ℝ}

/-- Bernoulli at base x^r and exponent p/r. The endpoint x = 0 needs no
logarithm or limit. -/
theorem power_loss_antitone {x : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hp : r ≤ p) :
    (1-x^p)/p ≤ (1-x^r)/r := by
  have hp0 := hr.trans_le hp
  have h := one_add_mul_self_le_rpow_one_add
    (s := x^r - 1) (by linarith only [Real.rpow_nonneg hx r])
    (p := p/r) ((one_le_div hr).mpr hp)
  rw [add_sub_cancel, ← Real.rpow_mul hx, mul_div_cancel₀ _ hr.ne'] at h
  rw [div_le_div_iff₀ hp0 hr]
  field_simp at h
  linarith only [h]

theorem kernel_scale (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : 0 < r) (hp : r ≤ p)
    (hp' : 1 < p) :
    kernel p q ≤ (p-1) * (1-q) * ((1-(1-q)^r)/r) := by
  have hp0 := hr.trans_le hp
  have hx := sub_nonneg.mpr hq.2
  calc
    kernel p q = (p-1) * (1-q) * ((1-(1-q)^p)/p) := by
      unfold kernel
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_loss_antitone hx hr hp)
      (mul_nonneg (sub_nonneg.mpr hp'.le) hx)

theorem kernel_volume (hp : 1 < p) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    kernel p q ≤ (p-1) * q := by
  have h := kernel_scale hq zero_lt_one hp.le hp
  rw [Real.rpow_one, sub_sub_cancel, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sub_nonneg.mpr hp.le) (sub_le_self _ hq.1)) hq.1)

/-- Extend an estimate at exponent r to an entire window. Smaller
exponents use monotonicity, larger ones cost at most the ratio (p-1)/(r-1). -/
theorem kernel_window {K : ℝ} (hr : 1 < r) (hp : 1 < p)
    (hK : 1 ≤ K) (hpr : p - 1 ≤ K * (r - 1)) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    kernel p q ≤ K * kernel r q := by
  rcases le_total p r with h | h
  · exact (kernel_mono hp h hq).trans (le_mul_of_one_le_left (kernel_nonneg hr hq) hK)
  have hr0 := zero_lt_one.trans hr
  have hq0 := sub_nonneg.mpr hq.2
  have hq1 := Real.rpow_le_one hq0 (sub_le_self _ hq.1) hr0.le
  calc
    kernel p q ≤ (p-1) * (1-q) * ((1-(1-q)^r)/r) := kernel_scale hq hr0 h hp
    _ ≤ K * (r-1) * (1-q) * ((1-(1-q)^r)/r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpr hq0)
        (div_nonneg (sub_nonneg.mpr hq1) hr0.le)
    _ = K * kernel r q := by
      unfold kernel
      field_simp

theorem kernel_eight (hp : p ∈ Set.Ioc (1 : ℝ) 6.70) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    kernel p q ≤ (5.7/5) * kernel 6 q :=
  kernel_window (by norm_num) hp.1 (by norm_num) (by linarith only [hp.2]) hq

theorem kernel_seven_window (hp : p ∈ Set.Ioc (1 : ℝ) 7.141) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    kernel p q ≤ (6.141/6) * kernel 7 q :=
  kernel_window (by norm_num) hp.1 (by norm_num) (by linarith only [hp.2]) hq

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {b : ℝ}

theorem kernel_integrable (hp : 1 < p) (hm : Measurable v)
    (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y) :
    Integrable (fun t => kernel p (level ν v t)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hi := level_integrable hm hv hv0
  have hc : Continuous (kernel p) := by
    have hp0 : 0 ≤ p := zero_le_one.trans hp.le
    unfold kernel
    exact (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.sub ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr hp0)))
  exact (hi.const_mul (p-1)).mono_nonneg
    (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (.of_forall fun t => kernel_nonneg hp (level_mem v t))
    (.of_forall fun t => kernel_volume hp (level_mem v t))

theorem layer_window {K : ℝ} (hb : 0 < b) (hp : 1 < p) (hr : 1 < r)
    (hpr : ∀ q ∈ Set.Icc (0 : ℝ) 1, kernel p q ≤ K * kernel r q)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y) :
    T2 b p ν v / b ≤ K * (T2 b r ν v / b) := by
  rw [T2_div hb, T2_div hb, ← integral_const_mul]
  exact integral_mono (kernel_integrable hp hm hv hv0)
    ((kernel_integrable hr hm hv hv0).const_mul K)
    (fun t => hpr _ (level_mem v t))

theorem layer_eight (hb : 0 < b) (hp : p ∈ Set.Ioc (1 : ℝ) 6.70)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y) :
    T2 b p ν v / b ≤ (5.7/5) * (T2 b 6 ν v / b) :=
  layer_window hb hp.1 (by norm_num) (fun _ => kernel_eight hp) hm hv hv0

theorem layer_seven (hb : 0 < b) (hp : p ∈ Set.Ioc (1 : ℝ) 7.141)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y) :
    T2 b p ν v / b ≤ (6.141/6) * (T2 b 7 ν v / b) :=
  layer_window hb hp.1 (by norm_num) (fun _ => kernel_seven_window hp) hm hv hv0

/-- eight.md §3, with a uniform constant of 0.89 for 1 < p ≤ 6.70. -/
theorem second_bound_eight {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ b p : ℝ}
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 6.70) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.89 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have h6 := second_bound (p := 6) hb (by norm_num) hρ hf hf01 hm hv hv0 hgeo
  have h0 : 0 ≤ T2 b 6 ν v / b := div_nonneg (T2_nonneg hb.le (by norm_num)) hb.le
  linarith only [layer_eight hb hp hm hv hv0, h6, h0]

/-- seven-next.md §2, with a uniform constant of 0.90 for 1 < p ≤ 7.141. -/
theorem second_bound_seven {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ b p : ℝ}
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 7.141) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.90 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have h7 := second_bound_seven_base (p := 7) hb (by norm_num) hρ hf hf01 hm hv hv0 hgeo
  have h0 : 0 ≤ T2 b 7 ν v / b := div_nonneg (T2_nonneg hb.le (by norm_num)) hb.le
  linarith only [layer_seven hb hp hm hv hv0, h7, h0]

end JointEntropy
