import JointEntropy.RowData
import JointEntropy.MidFirstDefs

/-! Bounded-row geometry at the physical price 0.173. In particular
no lower cutoff on the row lengths is needed for the integrability of
the weighted prices or of the final row term. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy
variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {I : Y → Set ℝ} {R F : ℝ}

/-- Raw, unnormalized lengths and a test against the empty prefix. -/
theorem mid_row_geometry (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    Measurable l ∧ Measurable v ∧ Integrable l δ ∧ Integrable v δ ∧
    (∀ y, l y ∈ Icc (0:ℝ) R) ∧ (∀ y, v y ∈ Icc (0:ℝ) (l y / 2)) := by
  intro l v
  have hl : Measurable l := (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hlR (y : Y) : l y ∈ Icc (0:ℝ) R := by
    refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono (μ := volume) (hs y) measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR])
  have hi : Integrable l δ := by
    refine Integrable.of_bound hl.aestronglyMeasurable R ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hlR y).1]
    exact (hlR y).2
  have hd : (0.173 : ℝ) ∈ Icc (1/6:ℝ) 0.173 := by norm_num
  have he := row_height hR hs hI (by norm_num : (0:ℝ) ≤ 0.173)
  obtain ⟨hm, hv, hv0, _⟩ := initial_data (δ := δ) (rate_bounds hd).1 (rows_measurable hI)
    (fun y => rowIndicator_binary (I y)) he
  refine ⟨hl, hm, hi, hv, hlR, fun y => ⟨hv0 y, ?_⟩⟩
  refine (height_at_bounds hd (I y)).2.trans_eq ?_
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold l
  field_simp

/-- Every summand of the row integral exists as a genuine Bochner integral. -/
theorem mid_row_components (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (hF : 1 ≤ F) :
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    Integrable (fun y => psi (l y)) δ ∧
    Integrable (fun y => l y * positivePrice F (2 * Real.log 2 * v y / l y - Real.log (l y))) δ ∧
    Integrable (fun y => cutPsi F (l y - v y)) δ := by
  intro l v
  obtain ⟨hl, hm, _, hv, hlR, hvle⟩ := mid_row_geometry (δ := δ) hR hs hI
  have hfR (y : Y) : l y - v y ∈ Icc (0:ℝ) R := by
    obtain ⟨hl0, hl1⟩ := hlR y
    obtain ⟨hv0, hv1⟩ := hvle y
    exact ⟨sub_nonneg.mpr (hv1.trans (half_le_self hl0)), (sub_le_self _ hv0).trans hl1⟩
  exact ⟨psi_integrable hl hlR,
    weighted_price_integrable hF hl hlR (measurable_const.mul hm) (hv.const_mul _),
    cutPsi_integrable hF (hl.sub hm) hfR⟩

theorem mid_row_data (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (hF : 1 ≤ F) (h s : ℝ) :
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    Measurable v ∧ Integrable v δ ∧ Integrable l δ ∧
    (∀ y, v y ∈ Icc (0:ℝ) (l y / 2)) ∧
    Integrable (fun y => rowTerm F h s (l y) (v y)) δ := by
  intro l v
  obtain ⟨_, hm, hi, hv, _, hvle⟩ := mid_row_geometry (δ := δ) hR hs hI
  obtain ⟨hp, hw, hc⟩ := mid_row_components (δ := δ) hR hs hI hF
  exact ⟨hm, hv, hi, hvle, ((hp.sub hw).sub (hc.const_mul (F*h))).add
    (hv.const_mul (s-2*Real.log 2))⟩

end JointEntropy

