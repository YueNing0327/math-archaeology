import JointEntropy.TenPrice
import JointEntropy.GridInvoiceLimit

/-! Continuity and measurability of the ten-dimensional section price.
The old price at r = 9 gives an integrable envelope even on vanishing
fibers. No assertion about convergence of the unweighted logarithm at
zero length is needed. -/

open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Grid.Dec
variable {d : ℕ} {r : ℝ} {S : Set (Pt d)}

theorem unitCost_dom (hr : Ten.admissible r) (A : Set ℝ) (hs : A ⊆ Ioo 0 1) :
    |unitCost (Ten.B r) A| ≤ 1.431 * unitCost (midB 9) A := by
  have hu : 0 ≤ midVerticalCost A := by
    rw [mid_verticalCost_eq]
    have hl : volume.real A ≤ 1 := by
      simpa [Real.volume_real_Ioo] using measureReal_mono (μ := volume) hs measure_Ioo_lt_top.ne
    have h := height_at_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173) A
    exact sub_nonneg.mpr ((Real.log_nonpos measureReal_nonneg hl).trans
      (div_nonneg (mul_nonneg (by positivity) h.1) measureReal_nonneg))
  have hlin := Ten.B_slope hr hu
  rw [Ten.B_zero hr (by norm_num : (0:ℝ) ≤ 0.58), sub_zero, sub_zero] at hlin
  simp only [unitCost, abs_of_nonneg (add_nonneg hu (Ten.B_nonneg hr _))]
  linarith only [hlin, midB_nonneg (by norm_num : (9:ℝ) ≤ 9) (midVerticalCost A)]

private theorem price_dom (hr : Ten.admissible r) (A : Set ℝ) (hs : A ⊆ Ioo 0 1) :
    |sectionPrice (Ten.B r) A| ≤ 1.431 * |sectionPrice (midB 9) A| := by
  rw [sectionPrice, sectionPrice, abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((unitCost_dom hr A hs).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) (abs_nonneg _)

theorem sectionPrice_bound (hr : Ten.admissible r) (A : Set ℝ) (hs : A ⊆ Ioo 0 1) :
    |sectionPrice (Ten.B r) A| ≤ 6 := by
  linarith only [price_dom hr A hs, Grid.sectionPrice_bound (by norm_num : (9:ℝ) ≤ 9) hs]

theorem sectionPrice_limit (hr : Ten.admissible r) {A : ℕ → Set ℝ} {B : Set ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hb : MeasurableSet B) (hbs : B ⊆ Ioo 0 1)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => sectionPrice (Ten.B r) (A n)) atTop (𝓝 (sectionPrice (Ten.B r) B)) := by
  by_cases h0 : volume.real B = 0
  · have h := (Grid.sectionPrice_limit (by norm_num : (9:ℝ) ≤ 9) hm hs hb hbs hc).abs.const_mul
      (1.431:ℝ)
    rw [show sectionPrice (midB 9) B = 0 by simp [sectionPrice, h0], abs_zero, mul_zero] at h
    have h' := h.neg
    rw [neg_zero] at h'
    rw [show sectionPrice (Ten.B r) B = 0 by simp [sectionPrice, h0]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' h
      (fun n => (abs_le.mp (price_dom hr (A n) (hs n))).1)
      (fun n => (abs_le.mp (price_dom hr (A n) (hs n))).2)
  have hl := Comp.section_length_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hc
  have hd := Comp.delta_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hbs hc
  have hu : Tendsto (fun n => midVerticalCost (A n)) atTop (𝓝 (midVerticalCost B)) := by
    simp_rw [mid_verticalCost_eq]
    exact (hd.div hl h0).sub (hl.log h0)
  exact hl.mul (hu.add ((Ten.B_continuous hr).continuousAt.tendsto.comp hu))

theorem unitCost_measurable (hr : Ten.admissible r) (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => unitCost (Ten.B r) (fiber S k x)) := by
  have hg := invoice_fiber_graph hS k
  have hw := invoice_length_measurable hS k
  have he := row_height zero_le_one (invoice_fiber_sub hsub k) hg (by norm_num : (0:ℝ) ≤ 0.173)
  have hm : Measurable (fun x => height 0.173 (fiber S k x)) := by
    simp_rw [he]
    exact initialHeight_measurable (rate_bounds (d := 0.173) (by norm_num)).1
      (rows_measurable hg) (fun _ => rowIndicator_mem _)
  have hv : Measurable (fun x => midVerticalCost (fiber S k x)) := by
    simp_rw [mid_verticalCost_eq]
    exact ((measurable_const.mul hm).div hw).sub hw.log
  exact hv.add ((Ten.B_continuous hr).measurable.comp hv)

theorem price_measurable (hr : Ten.admissible r) (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => sectionPrice (Ten.B r) (fiber S k x)) :=
  (invoice_length_measurable hS k).mul (unitCost_measurable hr hS hsub k)

theorem invoice_limit (hr : Ten.admissible r) {A : ℕ → Set (Pt d)} {S : Set (Pt d)}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hsub : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) (k : Fin d) :
    Tendsto (fun n => invoice (Ten.B r) (A n) k) atTop (𝓝 (invoice (Ten.B r) S k)) := by
  unfold invoice
  apply tendsto_integral_of_dominated_convergence (fun _ => (6:ℝ))
  · exact fun n => (price_measurable hr (hm n) (hs n) k).aestronglyMeasurable
  · exact integrableOn_const (by rw [unit_volume]; simp)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact sectionPrice_bound hr _ (invoice_fiber_sub (hs n) k x)
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact sectionPrice_limit hr (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x)
      (invoice_fiber_sub hsub k x) hx

end JointEntropy.Grid.Dec
