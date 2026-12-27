import JointEntropy.MidFirstTransverse
import JointEntropy.MidEntropy
import JointEntropy.Bounded

/-! Actual row overlap in the middle-dimensional tall regime. All integrals
are in the original coordinates, and the comparison is applied to corrected
entropy before the height budget is subtracted. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R S b p L h₂ : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

/-- All admissible prices with the same actual height kernel and the
same corrected entropy. No estimate on the entropy of a diagram is input. -/
theorem mid_corrected_allocation
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 6.21) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b) :
    let v := fun y => height 0.173 (I y)
    let T := rawT2 b p (volume.restrict U) v
    0 ≤ T ∧ ∀ t ∈ Icc 0 (cap (rate 0.173) b),
      t * (∫ y in U, v y) + (1-rate 0.173*t)/0.81*T ≤ correctedEntropyAt 0.173 U I := by
  intro v T
  have hd : (0.173:ℝ) ∈ Icc (1/6) 0.173 := by norm_num
  have hr := rate_strict_bounds hd
  have hf := rows_measurable hI
  have hf01 (y : ℝ) := rowIndicator_binary (I y)
  obtain ⟨hm, hv, hv0, hg⟩ := initial_data (δ := volume.restrict U) hr.1.le hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 0.173))
  constructor
  · have hprob := (bad_data hm hv hv0 hb.1 he).1
    unfold T
    rw [rawT2_eq p hm hv hv0 hb.1 he]
    exact T2_nonneg hb.1.le hp.1
  intro t ht
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  have hstar := entropy_le_corrected_at hd hU hS hUs hR hs hI
  rw [entropy_restrict hsupp] at hstar
  exact (full_allocation_mid hb he hp (Ioo_subset_Ioc_self hr) ht hf hf01 hm hv hv0 hg).trans hstar

/-- For b ≤ 1/4 only the residual coefficient is used; above 1/4
the cap leaves enough entropy to pay h₂ T₂ at the full coefficient. -/
private theorem mid_split_budget {E V T : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (h₂0 : 0 ≤ h₂) (hN : 0 < L-0.81*h₂)
    (hkeep : 0.81*h₂ < 0.65*L) (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 (cap (rate 0.173) b), t*V + (1-rate 0.173*t)/0.81*T ≤ E) :
    (if b ≤ 1/4 then L-0.81*h₂ else L)*cap (rate 0.173) b*V ≤ L*E - h₂*T := by
  have hr := (rate_strict_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)).1
  have hc : 0 ≤ cap (rate 0.173) b :=
    le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hh := h _ ⟨hc, le_rfl⟩
  by_cases hsmall : b ≤ 1/4
  · rw [ite_eq_left hsmall]
    have ht := h 0 ⟨le_rfl, hc⟩
    have ht' : T ≤ 0.81 * E := by
      rwa [zero_mul, zero_add, mul_zero, sub_zero, one_div,
        inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 0.81)] at ht
    have hrate := ((le_cap_iff hr).mp (le_refl (cap (rate 0.173) b))).1
    have huv : cap (rate 0.173) b * V ≤ E :=
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by linarith only [hrate,hb.1])
        (by norm_num : (0:ℝ) ≤ 0.81)) hT)).trans hh
    linarith only [mul_le_mul_of_nonneg_left huv hN.le, mul_le_mul_of_nonneg_left ht' h₂0]
  · rw [ite_eq_right hsmall]
    have hL : 0 ≤ L := by linarith only [h₂0,hN]
    have hk := (price_bounds_mid ⟨le_of_not_ge hsmall, hb.2⟩).2
    have hc' := mul_le_mul_of_nonneg_left
      (show cap (rate 0.173) b ≤ price b from min_le_right _ _) hr.le
    have hpay : h₂ ≤ L*((1-rate 0.173*cap (rate 0.173) b)/0.81) := by
      rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 0.81)]
      linarith only [hkeep, mul_le_mul_of_nonneg_left
        (show (0.65:ℝ) ≤ 1-rate 0.173*cap (rate 0.173) b by linarith only [hk,hc']) hL]
    linarith only [mul_le_mul_of_nonneg_left hh hL, mul_le_mul_of_nonneg_right hpay hT]

theorem mid_overlap
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 6.21) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height 0.173 (I y)} = b)
    (h₂0 : 0 ≤ h₂) (hN : 0 < L-0.81*h₂) (hkeep : 0.81*h₂ < 0.65*L) :
    let v := fun y => height 0.173 (I y)
    (if b ≤ 1/4 then L-0.81*h₂ else L)*cap (rate 0.173) b*(∫ y in U, v y) ≤
      L*correctedEntropyAt 0.173 U I - h₂*rawT2 b p (volume.restrict U) v := by
  obtain ⟨hT, h⟩ := mid_corrected_allocation hU hS hUs hR hs hI hp hb he
  exact mid_split_budget hb h₂0 hN hkeep hT h

end JointEntropy

