import JointEntropy.NineBudgetDefs
import JointEntropy.MidFirstTransverse
import JointEntropy.Scale
import JointEntropy.Bounded

/-! Nine dimensions: the exponent-six coefficient 0.777 scales to
0.777 × 5.41/5 = 0.840714.  The geometry uses d = 1/6, so the actual
price cap is computed with ρ = 1/(12 log 2). -/
noncomputable section
open MeasureTheory Function Set
namespace JointEntropy.Nine

section Allocation

theorem second_bound_nine {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ b p : ℝ}
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 6.410) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.841 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have h6 := second_bound_tight (p := 6) hb (by norm_num) hρ hf hf01 hm hv hv0 hgeo
  have h0 : 0 ≤ T2 b 6 ν v / b := div_nonneg (T2_nonneg hb.le (by norm_num)) hb.le
  have hscale := layer_window (r := 6) (K := 5.41/5) hb hp.1 (by norm_num)
    (fun _ hq => kernel_window (by norm_num) hp.1 (by norm_num)
      (by linarith only [hp.2]) hq) hm hv hv0
  linarith only [hscale, h6, h0]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {b ρ p t : ℝ}

theorem full_allocation_nine
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6.410) (hρ : ρ ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Icc 0 (cap ρ b))
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    t*(∫ y, v y ∂δ) + (1-ρ*t)/0.841 * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  obtain ⟨hpbad, hi, _, _⟩ := bad_data hm hv hv0 hb.1 he
  exact joint_of_second hb he hρ.1 ht (by norm_num) hf hf01 hm hv hv0 hgeo
    (second_bound_nine hb.1 hp (Ioc_subset_Icc_self hρ) hf hf01 hm hi hv0 hgeo)

end Allocation

private theorem rho_rate : rho = JointEntropy.rate (1/6) := by
  rw [rho, JointEntropy.rate, div_div]
  norm_num [← mul_assoc]

private theorem rho_price {b : ℝ} (hb : 1/4 ≤ b) : rho * JointEntropy.price b ≤ 1/3 := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1/4) hb
  rw [one_div, Real.log_inv, Real.log_four_eq] at hl
  have hc : 0 < 12 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  rw [rho, JointEntropy.price, div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith only [hl]

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R S b p L h₂ : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

/-- All admissible prices with the same actual height kernel and the
same corrected entropy. No estimate on the entropy of a diagram is input. -/
theorem mid_corrected_allocation
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Icc (6.409:ℝ) 6.410) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    let v := fun y => height (1/6) (I y)
    let T := rawT2 b p (volume.restrict U) v
    0 ≤ T ∧ ∀ t ∈ Icc 0 (cap rho b),
      t * (∫ y in U, v y) + (1-rho*t)/0.841*T ≤ correctedEntropyAt (1/6) U I := by
  intro v T
  have hp' : p ∈ Ioc (1:ℝ) 6.410 := ⟨by linarith only [hp.1], hp.2⟩
  rw [rho_rate]
  have hd : (1/6:ℝ) ∈ Icc (1/6) 0.173 := by norm_num
  have hr := rate_strict_bounds hd
  have hf := rows_measurable hI
  have hf01 (y : ℝ) := rowIndicator_binary (I y)
  obtain ⟨hm, hv, hv0, hg⟩ := initial_data (δ := volume.restrict U) hr.1.le hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6))
  constructor
  · have hprob := (bad_data hm hv hv0 hb.1 he).1
    unfold T
    rw [rawT2_eq p hm hv hv0 hb.1 he]
    exact T2_nonneg hb.1.le hp'.1
  intro t ht
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  have hstar := entropy_le_corrected_at hd hU hS hUs hR hs hI
  rw [entropy_restrict hsupp] at hstar
  exact (full_allocation_nine hb he hp' (Ioo_subset_Ioc_self hr) ht hf hf01 hm hv hv0 hg).trans hstar

/-- For b ≤ 1/4 only the residual coefficient is used; above 1/4
the cap leaves enough entropy to pay h₂ T₂ at the full coefficient. -/
private theorem mid_split_budget {E V T : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (h₂0 : 0 ≤ h₂) (hN : 0 < L-0.841*h₂)
    (hkeep : 0.841*h₂ < 0.65*L) (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 (cap rho b), t*V + (1-rho*t)/0.841*T ≤ E) :
    (if b ≤ 1/4 then L-0.841*h₂ else L)*cap rho b*V ≤ L*E - h₂*T := by
  have hr : 0 < rho := rho_rate.symm ▸ (rate_strict_bounds (by norm_num : (1/6:ℝ) ∈ Icc (1/6) 0.173)).1
  have hc : 0 ≤ cap rho b :=
    le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hh := h _ ⟨hc, le_rfl⟩
  by_cases hsmall : b ≤ 1/4
  · rw [ite_eq_left hsmall]
    have ht := h 0 ⟨le_rfl, hc⟩
    have ht' : T ≤ 0.841 * E := by
      rwa [zero_mul, zero_add, mul_zero, sub_zero, one_div,
        inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 0.841)] at ht
    have hrate := ((le_cap_iff hr).mp (le_refl (cap rho b))).1
    have huv : cap rho b * V ≤ E :=
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by linarith only [hrate,hb.1])
        (by norm_num : (0:ℝ) ≤ 0.841)) hT)).trans hh
    linarith only [mul_le_mul_of_nonneg_left huv hN.le, mul_le_mul_of_nonneg_left ht' h₂0]
  · rw [ite_eq_right hsmall]
    have hL : 0 ≤ L := by linarith only [h₂0,hN]
    have hk := rho_price (le_of_not_ge hsmall)
    have hc' := mul_le_mul_of_nonneg_left
      (show cap rho b ≤ JointEntropy.price b from min_le_right _ _) hr.le
    have hpay : h₂ ≤ L*((1-rho*cap rho b)/0.841) := by
      rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 0.841)]
      linarith only [hkeep, mul_le_mul_of_nonneg_left
        (show (0.65:ℝ) ≤ 1-rho*cap rho b by linarith only [hk,hc']) hL]
    linarith only [mul_le_mul_of_nonneg_left hh hL, mul_le_mul_of_nonneg_right hpay hT]

theorem mid_overlap
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Icc (6.409:ℝ) 6.410) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (h₂0 : 0 ≤ h₂) (hN : 0 < L-0.841*h₂) (hkeep : 0.841*h₂ < 0.65*L) :
    let v := fun y => height (1/6) (I y)
    (if b ≤ 1/4 then L-0.841*h₂ else L)*cap rho b*(∫ y in U, v y) ≤
      L*correctedEntropyAt (1/6) U I - h₂*rawT2 b p (volume.restrict U) v := by
  obtain ⟨hT, h⟩ := mid_corrected_allocation hU hS hUs hR hs hI hp hb he
  exact mid_split_budget hb h₂0 hN hkeep hT h

end JointEntropy.Nine
