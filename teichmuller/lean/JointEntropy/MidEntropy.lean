import JointEntropy.Scale
import JointEntropy.Joint

/-! The 6.21 exponent window in unified_mid.md §2. The six-exponent
bound .777 is enough since .777 × (5.21 / 5) = .809634. -/

open MeasureTheory Function Set
namespace JointEntropy

theorem second_bound_mid {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ b p : ℝ}
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 6.21) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.81 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have h6 := second_bound_tight (p := 6) hb (by norm_num) hρ hf hf01 hm hv hv0 hgeo
  have h0 : 0 ≤ T2 b 6 ν v / b := div_nonneg (T2_nonneg hb.le (by norm_num)) hb.le
  have hscale := layer_window (r := 6) (K := 5.21/5) hb hp.1 (by norm_num)
    (fun _ hq => kernel_window (by norm_num) hp.1 (by norm_num)
      (by linarith only [hp.2]) hq) hm hv hv0
  linarith only [hscale, h6, h0]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {b ρ p t : ℝ}

theorem full_allocation_mid
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6.21) (hρ : ρ ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Icc 0 (cap ρ b))
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    t*(∫ y, v y ∂δ) + (1-ρ*t)/0.81 * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  obtain ⟨hpbad, hi, _, _⟩ := bad_data hm hv hv0 hb.1 he
  exact joint_of_second hb he hρ.1 ht (by norm_num) hf hf01 hm hv hv0 hgeo
    (second_bound_mid hb.1 hp (Ioc_subset_Icc_self hρ) hf hf01 hm hi hv0 hgeo)

/-- The full logarithmic price remains admissible down to b = 1/4.
Both bounds hold at the two endpoints. -/
theorem price_bounds_mid (hb : b ∈ Icc (1/4:ℝ) 1) :
    rate 0.173 * price b ≤ 1-b ∧ rate 0.173 * price b ≤ 0.346 := by
  have h : rate 0.173 * price b ≤ 0.346 := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1/4) hb.1
    rw [one_div, Real.log_inv, Real.log_four_eq] at hl
    have hc : 0 < 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
    rw [rate, price, div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith only [hl]
  refine ⟨?_, h⟩
  rcases le_total b (1/2) with hb' | hb'
  · linarith only [h, hb']
  exact (price_bounds ⟨hb', hb.2⟩ (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)).1

theorem keep_mid (hb : b ∈ Icc (1/4:ℝ) 1) : 0.654 ≤ keep 0.173 b := by
  unfold keep
  linarith only [(price_bounds_mid hb).2]

/-- Full price with the uniform .65 retention from the middle-dimensional
argument. The RHS is the actual original entropy, not a rescaled variant. -/
theorem joint_entropy_mid
    (hb : b ∈ Icc (1/4:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6.21)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + rate 0.173 * f z x * (1-f y x)) ∂μ) :
    price b*(∫ y, v y ∂δ) + 0.65/0.81 * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨by linarith only [hb.1], hb.2⟩
  have hr := rate_strict_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)
  have ht : price b ∈ Icc 0 (cap (rate 0.173) b) :=
    ⟨price_nonneg (Ioc_subset_Icc_self hb'), (le_cap_iff hr.1).mpr
      ⟨(price_bounds_mid hb).1, le_rfl⟩⟩
  refine le_trans ?_ (full_allocation_mid hb' he hp ⟨hr.1, hr.2.le⟩ ht hf hf01 hm hv hv0 hgeo)
  have hbad := (bad_data hm hv hv0 hb'.1 he).1
  rw [rawT2_eq p hm hv hv0 hb'.1 he]
  have hk : 0.65 ≤ keep 0.173 b := le_trans (by norm_num) (keep_mid hb)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hk (by norm_num)) (T2_nonneg hb'.1.le hp.1)) _

end JointEntropy
