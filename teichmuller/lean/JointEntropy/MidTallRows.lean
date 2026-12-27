import JointEntropy.MidBudget
import JointEntropy.BudgetRows

/-! Consumption of the closed-box comparisons in the row estimates.
Here there is no seven-dimensional good-row credit: e is exactly zero. -/
open MeasureTheory Set
namespace JointEntropy
open MidTall

theorem mid_physical_signs {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    0 ≤ h p z ∧ 0 ≤ h₂ p z ∧ 0 < D p z := by
  refine ⟨?_, Cert.tall_h₂_nonneg hp hz, ?_⟩
  · rw [← (mid_coefficients_eq hp hz).1]
    have hg : 0 < midShortGamma p :=
      sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr (by simpa))
    have hr : midShortR p z ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (neg_nonpos.mpr hg.le)
    exact div_nonneg (sub_nonneg.mpr hr) (by unfold midShortQ midShortR; positivity)
  · unfold D Y X x tau
    positivity

theorem mid_cap_nonneg {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) : 0 ≤ cap (rate 0.173) b :=
  le_min (mul_nonneg (div_nonneg zero_le_one mid_caps.2.2.2.2.1.1.le) (sub_nonneg.mpr hb.2))
    (price_nonneg (Ioc_subset_Icc_self hb))

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v l : Y → ℝ} {b F p z : ℝ}

theorem mid_tall_rows
    (hm : Measurable v) (hv : Integrable v ν) (hl : Integrable l ν)
    (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (hi : Integrable (fun y => rowTerm F (h p z) (s p z) (l y) (v y)) ν)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : ν.real {y | 0 < v y} = b)
    (hF : 1 ≤ F) (hp : 1 < p) (hz : 0 < z) (hc : MidTallBudget F p z b) :
    let J := (if b ≤ 1/4 then N F p z else L F p z)*cap (rate 0.173) b
    0 ≤ D p z*b^2 + (∫ y, rowTerm F (h p z) (s p z) (l y) (v y) ∂ν) +
      J*(∫ y, v y ∂ν) := by
  intro J
  obtain ⟨hh, hh₂, hD⟩ := mid_physical_signs hp hz
  obtain ⟨ha, hN, _, hc⟩ := hc
  obtain ⟨hs,hd⟩ := max_le_iff.mp hc
  change demand F (a F p z) (D p z*b) - J ≤ s p z at hd
  have hJ : 0 ≤ J := by
    refine mul_nonneg ?_ (mid_cap_nonneg hb)
    split
    · exact hN.le
    · exact hN.le.trans (sub_le_self _ (mul_nonneg (by norm_num) hh₂))
  have hhlog : 0*(1-b) ≤ a F p z*Real.log (1+D p z*b/a F p z) := by
    rw [zero_mul]
    exact mul_nonneg ha.le (Real.log_nonneg (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hD.le hb.1.le) ha.le)))
  have ht := budget_rows hm hv hl hvl hi hb he hF hh ha rfl hD.le le_rfl
    (mul_nonneg (zero_le_one.trans hF) ha.le) (add_nonneg hs hJ) hhlog
    (by simpa [refund] using sub_le_iff_le_add.mp hd)
  have hr : (∫ y in {y | 0 < v y}, v y ∂ν) = ∫ y, v y ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      le_antisymm (not_lt.mp hy) (hvl y).1
  simpa [hr, goodCredit] using ht

/-- Empty bad class: the totalized layer kernel really is zero and no
logarithmic comparison at b = 0 is made. -/
theorem mid_no_bad (hvl : ∀ y, v y ∈ Icc (0:ℝ) (l y/2))
    (he : ν.real {y | 0 < v y} = 0) (hF : 1 ≤ F) (ha : 0 < a F p z) :
    rawT2 0 p ν v = 0 ∧ 0 ≤ ∫ y, rowTerm F (h p z) (s p z) (l y) (v y) ∂ν := by
  have hzero : ν {y | 0 < v y} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  constructor
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hm : ν {y | t < v y} = 0 :=
      measure_mono_null (fun _ hy => (mem_Ioi.mp ht).trans hy) hzero
    have hl : level ν v t = 0 := by simp [level, measureReal_def, hm]
    rw [hl, zero_mul]
  · apply integral_nonneg_of_ae
    have hnull : ∀ᵐ y ∂ν, ¬ 0 < v y := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hnull] with y hy
    have hzy : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
    rw [hzy]
    have hly : 0 ≤ l y := by linarith only [(hvl y).1, (hvl y).2]
    simpa using good_row (s := s p z) (b := 0) (e := 0) hF ha rfl (by simp) le_rfl hly

end JointEntropy

