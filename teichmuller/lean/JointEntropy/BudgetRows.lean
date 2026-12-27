import JointEntropy.RowData
import JointEntropy.GoodRow
import JointEntropy.BadRow
import JointEntropy.SevenBounded
import JointEntropy.Credit

/-! Seven-next §3. Keep the credit in the integrals over the two *original*
row classes, rather than introducing a conditional expectation a second time. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {b F a D h s e g L N P J h₂ Lstar : ℝ}

theorem budget_rows {v l : Y → ℝ}
    (hm : Measurable v) (hv : Integrable v ν) (hl : Integrable l ν)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (hi : Integrable (fun y => rowTerm F h s (l y) (v y)) ν)
    (hb : b ∈ Ioc (0:ℝ) 1) (hbad : ν.real {y | 0 < v y} = b)
    (hF : 1 ≤ F) (hh : 0 ≤ h) (ha : 0 < a) (ha' : a = 1-F*h)
    (hD : 0 ≤ D) (he : 0 ≤ e) (he' : e ≤ F*a)
    (hj : 0 ≤ s+J) (hz : e*(1-b) ≤ a*Real.log (1+D*b/a))
    (hd : demand F a (D*b+(1-b)*refund F a e) ≤ s+J) :
    let B := {y | 0 < v y}
    0 ≤ D*b^2 + (∫ y, rowTerm F h s (l y) (v y) ∂ν) +
      (J*(∫ y in B, v y ∂ν) + goodCredit b (e*(1-b)) (∫ y in Bᶜ, l y ∂ν)
        - e*(1-b)*(∫ y in B, l y - 2*v y ∂ν)) := by
  intro B
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm
  let g₀ := refund F a e
  let E := e*(1-b)
  let cost := fun y => rowTerm F h s (l y) (v y)
  have hC : Integrable cost ν := hi
  have hG : ν.real Bᶜ = 1-b := by rw [probReal_compl_eq_one_sub hB, show ν.real B = b from hbad]
  have hgc : goodCredit b E (∫ y in Bᶜ, l y ∂ν) = b*e*(∫ y in Bᶜ, l y ∂ν) := by
    by_cases hb1 : b = 1
    · have hzero : ν Bᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (by rw [hG, hb1, sub_self])
      simp [goodCredit, hb1, Measure.restrict_eq_zero.mpr hzero]
    · rw [goodCredit, ite_eq_right hb1]
      unfold E
      field_simp
  have hgood : (1-b)*(b*g₀) ≤ (∫ y in Bᶜ, cost y ∂ν) + b*e*(∫ y in Bᶜ, l y ∂ν) := by
    have hs : (∫ _ in Bᶜ, b*g₀ ∂ν) ≤ ∫ y in Bᶜ, (cost y + b*e*l y) ∂ν := by
      refine setIntegral_mono_on (integrable_const _) (hC.add (hl.const_mul _)).integrableOn
        hB.compl ?_
      intro y hy
      have hvy : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
      change b*g₀ ≤ rowTerm F h s (l y) (v y) + b*e*l y
      rw [hvy]
      exact good_row hF ha ha' (Ioc_subset_Icc_self hb) he (by linarith [(hvl y).2])
    rw [setIntegral_const, smul_eq_mul, hG, integral_add hC.restrict
      ((hl.const_mul _).restrict), integral_const_mul] at hs
    exact hs
  have hrest : b*(-(D*b+(1-b)*g₀)) ≤ (∫ y in B, cost y ∂ν) +
      J*(∫ y in B, v y ∂ν) - E*(∫ y in B, l y - 2*v y ∂ν) := by
    have ht : Integrable (fun y => l y - 2*v y) ν := hl.sub (hv.const_mul 2)
    have had : Integrable (fun y => cost y + J*v y) ν := hC.add (hv.const_mul J)
    have hs : (∫ _ in B, -(D*b+(1-b)*g₀) ∂ν) ≤
        ∫ y in B, (cost y + J*v y - E*(l y-2*v y)) ∂ν := by
      refine setIntegral_mono_on (integrable_const _)
        ((hC.add (hv.const_mul _)).sub (ht.const_mul _)).integrableOn hB ?_
      intro y hy
      have hl0 : 0 < l y := by linarith only [show 0 < v y from hy, (hvl y).2]
      have hrow := bad_row hF hh ha ha' hD (Ioc_subset_Icc_self hb) hl0 (hvl y)
        hj (mul_nonneg he (sub_nonneg.mpr hb.2)) (refund_nonneg hF ha he he') hz hd
      dsimp only [cost, E, g₀]
      linarith only [hrow]
    rw [setIntegral_const, smul_eq_mul, show ν.real B = b from hbad,
      integral_sub had.restrict (ht.const_mul E).restrict,
      integral_add hC.restrict ((hv.const_mul _).restrict), integral_const_mul, integral_const_mul] at hs
    exact hs
  change 0 ≤ D*b^2 + (∫ y, cost y ∂ν) +
    (J*(∫ y in B, v y ∂ν) + goodCredit b E (∫ y in Bᶜ, l y ∂ν) -
      E*(∫ y in B, l y-2*v y ∂ν))
  rw [hgc, ← integral_add_compl hB hC]
  linarith only [hgood, hrest]

end JointEntropy
