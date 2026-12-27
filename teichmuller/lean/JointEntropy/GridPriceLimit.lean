import JointEntropy.GridInvoiceDefs
import JointEntropy.CompLimit

/-! Continuity of the original normal price for almost everywhere
stabilizing sections. Empty limiting sections are handled by the entropy
envelope, not by passing to the limit in the unweighted logarithm. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid

variable {r : ℝ}

private theorem sectionPrice_envelope (hr : 9 ≤ r) {A : Set ℝ} (hs : A ⊆ Ioo 0 1) :
    0 ≤ sectionPrice (midB r) A ∧
    sectionPrice (midB r) A ≤ 1.377*(H (volume.real A) + Real.log 2 * volume.real A) := by
  have hd : (0.173:ℝ) ∈ Icc (1/6) 0.173 := by norm_num
  have hc : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hl : volume.real A ≤ 1 := by
    simpa [Real.volume_real_Ioo] using measureReal_mono (μ := volume) hs measure_Ioo_lt_top.ne
  obtain ⟨hlo,hhi⟩ := height_at_bounds hd A
  have hu : 0 ≤ midVerticalCost A := by
    rw [mid_verticalCost_eq]
    exact sub_nonneg.mpr ((Real.log_nonpos measureReal_nonneg hl).trans
      (div_nonneg (mul_nonneg hc.le hlo) measureReal_nonneg))
  have hlin := midB_slope_le hr hu
  rw [midB_zero hr (by norm_num : (0:ℝ) ≤ 0.21), sub_zero, sub_zero] at hlin
  have ha : volume.real A * midVerticalCost A ≤
      H (volume.real A) + Real.log 2 * volume.real A := by
    rw [midVerticalCost, corrected_section_at hd]
    exact add_le_add_right (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hhi) _
  change 0 ≤ volume.real A * (midVerticalCost A + midB r (midVerticalCost A)) ∧
    volume.real A * (midVerticalCost A + midB r (midVerticalCost A)) ≤ _
  refine ⟨mul_nonneg measureReal_nonneg (add_nonneg hu (midB_nonneg hr _)), ?_⟩
  linarith only [ha, mul_le_mul_of_nonneg_left hlin (measureReal_nonneg (μ := volume) (s := A))]

theorem sectionPrice_bound (hr : 9 ≤ r) {A : Set ℝ} (hs : A ⊆ Ioo 0 1) :
    |sectionPrice (midB r) A| ≤ 4 := by
  obtain ⟨hlo,hhi⟩ := sectionPrice_envelope hr hs
  rw [abs_of_nonneg hlo]
  have hl : 0 ≤ volume.real A := measureReal_nonneg
  have hc : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hhi, H_le hl, mul_le_of_le_one_left hl hc]

theorem sectionPrice_limit (hr : 9 ≤ r) {A : ℕ → Set ℝ} {B : Set ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hb : MeasurableSet B) (hbs : B ⊆ Ioo 0 1)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => sectionPrice (midB r) (A n)) atTop (𝓝 (sectionPrice (midB r) B)) := by
  have hl := Comp.section_length_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hc
  by_cases h0 : volume.real B = 0
  · have ht := ((continuous_H.continuousAt.tendsto.comp hl).add
      (hl.const_mul (Real.log 2))).const_mul (1.377:ℝ)
    simp only [h0, H_zero, mul_zero, add_zero] at ht
    rw [show sectionPrice (midB r) B = 0 by simp [sectionPrice, h0]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (sectionPrice_envelope hr (hs n)).1)
      (fun n => (sectionPrice_envelope hr (hs n)).2)
  have hd := Comp.delta_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hbs hc
  have hu : Tendsto (fun n => midVerticalCost (A n)) atTop (𝓝 (midVerticalCost B)) := by
    simp_rw [mid_verticalCost_eq]
    exact (hd.div hl h0).sub (hl.log h0)
  exact hl.mul (hu.add ((midB_continuous hr).continuousAt.tendsto.comp hu))

end JointEntropy.Grid
end
