import JointEntropy.Bounded
import JointEntropy.BudgetDefs
import JointEntropy.PositivePrice

/-! Bounded-row data for seven-next.md §3. There is no positive lower bound
on the row length. In particular we do not integrate log l by itself. -/

noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {I : Y → Set ℝ} {R F : ℝ} {l w : Y → ℝ}

private theorem compact_eval_integrable (hl : Measurable l)
    (hlR : ∀ y, l y ∈ Icc (0 : ℝ) R) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun y => g (l y)) δ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_bound_of_continuousOn
    hg.continuousOn
  exact Integrable.of_bound (hg.measurable.comp hl).aestronglyMeasurable C
    (.of_forall fun y => hC _ (hlR y))

/-- The price can diverge as l goes to zero. Its product with l is bounded
by the continuous x log x term and the original, undivided displacement. -/
theorem weighted_price_bound (hF : 1 ≤ F) {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    x * positivePrice F (u / x - Real.log x) ≤ (F - 1) * (|u| + |x * Real.log x|) := by
  have hF0 := sub_nonneg.mpr hF
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul]
    exact mul_nonneg hF0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h (t : ℝ) : positivePrice F t ≤ (F - 1) * |t| := by
    rcases le_total 0 t with ht | ht
    · simpa only [positivePrice_zero, sub_zero, abs_of_nonneg ht] using
        positivePrice_slope_le hF ht
    · rw [positivePrice, ite_eq_left ht]
      exact mul_nonneg hF0 (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (h _) hx.le).trans ?_
  have heq : x * |u / x - Real.log x| = |u - x * Real.log x| := by
    rw [← abs_of_nonneg hx.le, ← abs_mul, abs_of_nonneg hx.le, mul_sub, mul_div_cancel₀ _ hx.ne']
  rw [mul_left_comm x, heq]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hF0

theorem weighted_price_integrable (hF : 1 ≤ F) (hl : Measurable l)
    (hlR : ∀ y, l y ∈ Icc (0 : ℝ) R) (hw : Measurable w) (hwi : Integrable w δ) :
    Integrable (fun y => l y * positivePrice F (w y / l y - Real.log (l y))) δ := by
  have hlog := compact_eval_integrable (δ := δ) hl hlR Real.continuous_mul_log
  have hdom := (hwi.abs.add hlog.abs).const_mul (F - 1)
  have hm := hl.mul ((positivePrice_continuous hF).measurable.comp ((hw.div hl).sub hl.log))
  exact hdom.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun y => mul_nonneg (hlR y).1 (positivePrice_nonneg hF _))
    (.of_forall fun y => weighted_price_bound hF (hlR y).1 (w y))

theorem psi_integrable (hl : Measurable l) (hlR : ∀ y, l y ∈ Icc (0 : ℝ) R) :
    Integrable (fun y => psi (l y)) δ :=
  compact_eval_integrable hl hlR
    ((continuous_const.sub continuous_id').add Real.continuous_mul_log)

theorem cutPsi_integrable (hF : 1 ≤ F) (hl : Measurable l)
    (hlR : ∀ y, l y ∈ Icc (0 : ℝ) R) :
    Integrable (fun y => cutPsi F (l y)) δ := by
  have h := weighted_price_integrable hF hl hlR measurable_const
    (integrable_const (μ := δ) (0 : ℝ))
  simp only [zero_div, zero_sub] at h
  exact (psi_integrable hl hlR).sub h

/-- Raw, unnormalized lengths and a test against the empty prefix. -/
theorem row_geometry (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    Measurable l ∧ Measurable v ∧ Integrable l δ ∧ Integrable v δ ∧
    (∀ y, l y ∈ Icc (0:ℝ) R) ∧ (∀ y, v y ∈ Icc (0:ℝ) (l y / 2)) := by
  intro l v
  have hl : Measurable l := (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hlR (y : Y) : l y ∈ Icc (0:ℝ) R := by
    refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono (μ := volume) (hs y) measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR])
  have hi : Integrable l δ := compact_eval_integrable hl hlR continuous_id'
  have hr := (rate_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩).1
  have he := row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6)
  obtain ⟨hm, hv, hv0, _⟩ := initial_data (δ := δ) hr (rows_measurable hI)
    (fun y => rowIndicator_binary (I y)) he
  refine ⟨hl, hm, hi, hv, hlR, fun y => ⟨hv0 y, ?_⟩⟩
  change height (1/6) (I y) ≤ volume.real (I y) / 2
  rw [he]
  refine (prefixHeight_le hr initialRow_mem (rowIndicator_mem (I y))
    ⟨0, mem_Ici.mpr le_rfl⟩).trans_eq ?_
  have hy : MeasurableSet (I y) := measurable_prodMk_left hI
  simp only [initialRow, Ioo_self, rowIndicator, indicator_empty,
    diffCost, sub_zero, mul_one, zero_mul, mul_zero, add_zero]
  rw [integral_const_mul, integral_indicator hy, setIntegral_const, smul_eq_mul,
    measureReal_restrict_apply hy, inter_eq_self_of_subset_left (hs y)]
  ring

/-- Every summand of the row integral exists as a genuine Bochner integral. -/
theorem row_components (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (hF : 1 ≤ F) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    Integrable (fun y => psi (l y)) δ ∧
    Integrable (fun y => l y * positivePrice F (2 * Real.log 2 * v y / l y - Real.log (l y))) δ ∧
    Integrable (fun y => cutPsi F (l y - v y)) δ := by
  intro l v
  obtain ⟨hl, hm, _, hv, hlR, hvle⟩ := row_geometry (δ := δ) hR hs hI
  have hfR (y : Y) : l y - v y ∈ Icc (0:ℝ) R := by
    obtain ⟨hl0, hl1⟩ := hlR y
    obtain ⟨hv0, hv1⟩ := hvle y
    exact ⟨sub_nonneg.mpr (hv1.trans (half_le_self hl0)), (sub_le_self _ hv0).trans hl1⟩
  exact ⟨psi_integrable hl hlR,
    weighted_price_integrable hF hl hlR (measurable_const.mul hm) (hv.const_mul _),
    cutPsi_integrable hF (hl.sub hm) hfR⟩

theorem row_data (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (hF : 1 ≤ F) (h s : ℝ) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    Measurable v ∧ Integrable v δ ∧ Integrable l δ ∧
    (∀ y, v y ∈ Icc (0:ℝ) (l y / 2)) ∧
    Integrable (fun y => rowTerm F h s (l y) (v y)) δ := by
  intro l v
  obtain ⟨_, hm, hi, hv, _, hvle⟩ := row_geometry (δ := δ) hR hs hI
  obtain ⟨hp, hw, hc⟩ := row_components (δ := δ) hR hs hI hF
  exact ⟨hm, hv, hi, hvle, ((hp.sub hw).sub (hc.const_mul (F*h))).add
    (hv.const_mul (s-2*Real.log 2))⟩

end JointEntropy

