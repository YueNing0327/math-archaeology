import JointEntropy.LargeBudget
import JointEntropy.Tail
import JointEntropy.TailCoefficients

/-! Seven-next §§3–4. The unbounded z range is handled without a table. -/
noncomputable section
namespace JointEntropy
open Set MeasureTheory

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R q t₀ p b h h₂ D s z : ℝ}

theorem empty_layer_balance
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = 0)
    (hh : 0 ≤ h) (hL : 0 ≤ 1-9/8*1.776*h) :
    0 ≤ planeBalance q t₀ p 0 h h₂ D s U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  let ν := (volume : Measure ℝ).restrict U
  let v := fun y => height (1/6) (I y)
  let l := fun y => volume.real (I y)
  have hF : (1:ℝ) ≤ 1.776 := by norm_num
  obtain ⟨_, _, _, hvl, _⟩ := row_data (δ := ν) hR hs hI hF h s
  have hz : ν {y | 0 < v y} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  have hT : rawT2 0 p ν v = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hm : ν {y | t < v y} = 0 :=
      measure_mono_null (fun _ hy => (mem_Ioi.mp ht).trans hy) hz
    have hl : level ν v t = 0 := by simp [level, measureReal_def, hm]
    rw [hl, zero_mul]
  have hrow : 0 ≤ ∫ y, rowTerm 1.776 h s (l y) (v y) ∂ν := by
    apply integral_nonneg_of_ae
    have hzero : ∀ᵐ y ∂ν, ¬ 0 < v y := ae_iff.mpr (by simpa using hz)
    filter_upwards [hzero] with y hy
    have hzy : v y = 0 := le_antisymm (not_lt.mp hy) (hvl y).1
    rw [hzy]
    have gm := good_row (l := l y) (s := s) (b := 0) (e := 0) hF
      (show 0 < 1-1.776*h by linarith) rfl (by simp) le_rfl measureReal_nonneg
    simpa using gm
  have hH : 0 ≤ correctedEntropy U I :=
    le_trans (integral_nonneg fun x => H_nonneg (occ_mem_all (fun _ _ => rowIndicator_mem _ _) x))
      (entropy_le_corrected hU hS hUs hR hs hI)
  refine le_trans ?_ (budget_expand hU hlen hS hUs hR hs hI hq ht₀ hh)
  change 0 ≤ D*0^2 + (∫ y, rowTerm 1.776 h s (l y) (v y) ∂ν) +
    ((1 - 9/8*1.776*h)*correctedEntropy U I - h₂*rawT2 0 p ν v)
  rw [hT]
  linarith only [hrow, mul_nonneg hL hH]

/-- The two-layer plane inequality on z ≥ 20, including empty and full
bad-row classes. The auxiliary scale is 0.55 throughout. -/
theorem seven_tail
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (hp : p ∈ Icc (7.140:ℝ) 7.141) (hz : 20 ≤ z)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    0 ≤ planeBalance q t₀ p b (tailH p z) (tailH₂ p z) (tailD p z) (tailS p z) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  obtain ⟨hh, hh₂, ha, hL, hN, hD, hD', hs0, hend⟩ := tail_coefficients hp hz
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  rcases hb.1.eq_or_lt with h | h
  · rw [← h]
    exact empty_layer_balance hU hlen hS hUs hR hs hI hq ht₀ (he.trans h.symm) hh
      (le_trans (by norm_num : (0:ℝ) ≤ 0.88) hL)
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨h, hb.2⟩
  have ha' : tailA p z ≤ 1 := by unfold tailA; linarith only [hh]
  have hw := tail_b ha ha' hD hD' hs0 hend hb'
  exact large_budget hU hlen hS hUs hR hs hI hq ht₀ ⟨by linarith only [hp.1], hp.2⟩ he hb'
    hh hh₂ (lt_of_lt_of_le (by norm_num) ha) (le_trans (by norm_num) hD) hs0
    (by norm_num) hL (by norm_num) hN hw

end JointEntropy
