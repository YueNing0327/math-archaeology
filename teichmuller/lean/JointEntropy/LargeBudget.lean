import JointEntropy.Criterion
import JointEntropy.BudgetRows
import JointEntropy.PriceArea
import JointEntropy.FirstCorrected

/-! From the scalar seven-next (4) to the original two-dimensional
price inequality (1). The same rows are used in all integrals. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy

def planeBalance (q t₀ p b h h₂ D s : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  let v := fun y => height (1/6) (I y)
  1 - areaPrice q t₀ U I - h * (1 - areaPrice q t₀ U (firstRows I)) + D*b^2 -
    h₂ * rawT2 b p (volume.restrict U) v + s * (∫ y in U, v y)

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R q t₀ p b h h₂ D s L N e : ℝ}

/-- The first display of seven-next §3. In particular, the 9/8 factor
comes from comparison of the two actual corrected transverse entropies. -/
theorem budget_expand
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀) (hh : 0 ≤ h) :
    let v := fun y => height (1/6) (I y)
    let l := fun y => volume.real (I y)
    D*b^2 + (∫ y in U, rowTerm 1.776 h s (l y) (v y)) +
      ((1 - 9/8*1.776*h) * correctedEntropy U I - h₂ * rawT2 b p (volume.restrict U) v)
       ≤ planeBalance q t₀ p b h h₂ D s U I := by
  intro v l
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hc := first_corrected hU hS hUs hR hs hI
  have ho := area_original_le hU hS hUs hR hs hI hq ht₀
  have hf := area_first_ge hU hS hUs hR hs hI hq ht₀
  let original := fun y => psi (l y) -
    l y * positivePrice 1.776 (2*Real.log 2*v y/l y - Real.log (l y)) - 2*Real.log 2*v y
  let first := fun y => cutPsi 1.776 (l y-v y)
  obtain ⟨hi, hj, hk⟩ := row_components (δ := volume.restrict U) hR hs hI
    (by norm_num : (1:ℝ) ≤ 1.776)
  have hv : Integrable v (volume.restrict U) :=
    (row_data (δ := volume.restrict U) hR hs hI (by norm_num : (1:ℝ) ≤ 1.776) h s).2.1
  have hi' : Integrable original (volume.restrict U) :=
    (hi.sub hj).sub (hv.const_mul (2*Real.log 2))
  have hk' : Integrable first (volume.restrict U) := hk
  have heq : (∫ y in U, rowTerm 1.776 h s (l y) (v y)) =
      (∫ y in U, original y) - 1.776*h*(∫ y in U, first y) + s*(∫ y in U, v y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi' (hk'.const_mul _), ← integral_add
        (show Integrable (fun y => original y - 1.776*h*first y) (volume.restrict U) from
          hi'.sub (hk'.const_mul _)) (hv.const_mul _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [original, first, rowTerm]
    ring
  change correctedEntropy U I + (∫ y in U, original y) ≤ 1 - areaPrice q t₀ U I at ho
  change 1 - areaPrice q t₀ U (firstRows I) ≤ 1.776 *
    (correctedEntropy U (firstRows I) + (∫ y in U, first y)) at hf
  rw [heq]
  change _ ≤ 1 - areaPrice q t₀ U I - h * (1 - areaPrice q t₀ U (firstRows I)) +
    D*b^2 - h₂ * rawT2 b p (volume.restrict U) v + s * (∫ y in U, v y)
  linarith only [ho, mul_le_mul_of_nonneg_left hf hh, mul_le_mul_of_nonneg_left hc hh]

/-- Scalar-to-geometric theorem. It takes (4) and the two credit constraints
as a scalar test, but no estimate on actual sets or prices. -/
theorem large_budget
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (hp : p ∈ Ioc (1:ℝ) 7.141)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (hb : b ∈ Ioc (0:ℝ) 1)
    (hh : 0 ≤ h) (hh₂ : 0 ≤ h₂) (ha : 0 < 1-1.776*h)
    (hD : 0 ≤ D) (hs0 : 0 ≤ s)
    (hL : 0 < L) (hL' : L ≤ 1-9/8*1.776*h) (hN : 0 < N) (hN' : N ≤ L-0.90*h₂)
    (htest : BudgetTest (1-1.776*h) D s L N b) :
    0 ≤ planeBalance q t₀ p b h h₂ D s U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hF : (1:ℝ) ≤ 1.776 := by norm_num
  obtain ⟨e, he0, hem, hcredit, hzero, hpay⟩ := htest
  obtain ⟨hm, hv, hl, hvl, hi⟩ := row_data (δ := volume.restrict U) hR hs hI hF h s
  have hr := (rate_strict_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩).1
  have hj := (credit_zero hr hL hN ha hD hb).1
  have hrows := budget_rows hm hv hl hvl hi hb he hF hh ha rfl hD he0 hem
    (add_nonneg hs0 hj) hzero hpay
  have hent := seven_next_bounded (E := e*(1-b)) hU hlen hS hUs hR hs hI hp he hb
    hL hL' hh₂ hN hN' ⟨mul_nonneg he0 (sub_nonneg.mpr hb.2), hcredit⟩
  exact (hrows.trans (add_le_add le_rfl hent)).trans (budget_expand hU hlen hS hUs hR hs hI hq ht₀ hh)

end JointEntropy
