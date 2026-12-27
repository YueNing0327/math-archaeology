import JointEntropy.SheetIntegral
import JointEntropy.RowPrice

/-! The two prices on a common true sheet in seven-next §3. No positive lower
bound on the lengths and no separate integrability of their logarithms under
the base measure are assumed. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

/-- The argument is log Lⱼ - log Lᵢ on the occupied sheet. -/
def areaPrice (q t₀ : ℝ) (D : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  ∫ z, rowPrice q t₀ (verticalCost (I z.1) - crossCost D I z) ∂sheet D I

variable {q t₀ R S : ℝ} {D : Set ℝ} {I : ℝ → Set ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

private theorem sheet_one (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun _ => (1:ℝ)) (sheet D I) := by
  obtain ⟨_, _, hi, _⟩ := row_geometry (δ := volume.restrict D) hR hs hI
  exact (lift_by_rows (D := D) (w := fun _ => 1) hI hs measurable_const
    (by simpa only [mul_one] using hi)).1

private theorem sheet_price {w : ℝ × ℝ → ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (hi : Integrable w (sheet D I)) :
    Integrable (fun z => rowPrice q t₀ (w z)) (sheet D I) := by
  refine ((sheet_one hR hs hI).add (hi.abs.const_mul 3)).mono'
    ((rowPrice_continuous hq t₀).comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_rowPrice_le hq ht₀ _

theorem areaPrice_integrable
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀) :
    Integrable (fun z => rowPrice q t₀ (verticalCost (I z.1) - crossCost D I z)) (sheet D I) := by
  obtain ⟨hm, hi⟩ := vertical_data (D := D) hR hs hI
  have hu := (lift_by_rows hI hs hm hi).1
  exact sheet_price hR hs hI hq ht₀ (hu.sub (cross_data hD hS hDs hR hs hI).2.1)

/-- The deficit of the original diagram: equation preceding (4) in seven-next §3,
before including the first-layer and height-kernel terms. -/
theorem area_original_le
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    correctedEntropy D I + (∫ y in D, (psi (l y) -
      l y * positivePrice 1.776 (2 * Real.log 2 * v y / l y - Real.log (l y)) -
      2 * Real.log 2 * v y)) ≤ 1 - areaPrice q t₀ D I := by
  intro l v
  let U := fun y => verticalCost (I y)
  let W := fun y => 1 + U y + positivePrice 1.776 (U y)
  obtain ⟨hT, ht, het⟩ := cross_data hD hS hDs hR hs hI
  obtain ⟨hm, hu⟩ := vertical_data (D := D) hR hs hI
  obtain ⟨_, _, hl, _, _⟩ := row_geometry (δ := volume.restrict D) hR hs hI
  obtain ⟨_, hw, _⟩ := row_components (δ := volume.restrict D) hR hs hI (by norm_num : (1:ℝ) ≤ 1.776)
  have hwm : Measurable W :=
    (measurable_const.add hm).add ((positivePrice_continuous (by norm_num : (1:ℝ) ≤ 1.776)).measurable.comp hm)
  have hwi : Integrable (fun y => l y * W y) (volume.restrict D) := by
    simp only [W, mul_add, mul_one]
    refine (hl.add hu).add ?_
    simp only [U, verticalCost_eq]
    exact hw
  obtain ⟨hW, heW⟩ := lift_by_rows hI hs hwm hwi
  have hp := areaPrice_integrable hD hS hDs hR hs hI hq ht₀
  have hbound : areaPrice q t₀ D I ≤ (∫ y in D, l y * W y) - correctedEntropy D I := by
    unfold l
    rw [← heW, ← het, ← integral_sub hW ht]
    exact integral_mono hp (hW.sub ht) fun z => original_price_le hq (hT z) _
  have heq (y : ℝ) : psi (l y) -
      l y * positivePrice 1.776 (2 * Real.log 2 * v y / l y - Real.log (l y)) -
      2 * Real.log 2 * v y = 1 - l y * W y := by
    have h := corrected_section (I y)
    change l y * U y = -l y * Real.log (l y) + 2 * Real.log 2 * v y at h
    have hU : 2 * Real.log 2 * v y / l y - Real.log (l y) = U y := (verticalCost_eq _).symm
    rw [hU, psi]
    unfold W
    linarith only [h]
  simp_rw [heq]
  rw [integral_sub (integrable_const _) hwi, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  linarith only [hbound]

/-- The first-layer upper bound. The two prices are evaluated on the same
compressed diagram, not on a separately chosen family of intervals. -/
theorem area_first_ge
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht₀ : 0.284 ≤ t₀) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    1 - areaPrice q t₀ D (firstRows I) ≤ 1.776 *
      (correctedEntropy D (firstRows I) + (∫ y in D, cutPsi 1.776 (l y - v y))) := by
  intro l v
  let J := firstRows I
  let f := fun y => volume.real (J y)
  let U := fun y => verticalCost (J y)
  let W := fun y => rowPrice q t₀ (U y)
  have hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1} := firstRows_graph hR hs hI
  have hJsub (y : ℝ) : J y ⊆ Ioo 0 R :=
    Ioo_subset_Ioo_right (firstHeight_mem hR (hs y)).2
  obtain ⟨hT, ht, het⟩ := cross_data hD hS hDs hR hJsub hJ
  obtain ⟨hm, hu⟩ := vertical_data (D := D) hR hJsub hJ
  obtain ⟨hfm, _, hf, _, hfr, _⟩ := row_geometry (δ := volume.restrict D) hR hJsub hJ
  have hwm : Measurable W := (rowPrice_continuous hq t₀).measurable.comp hm
  have hwi : Integrable (fun y => f y * W y) (volume.restrict D) := by
    refine (hf.add (hu.abs.const_mul 3)).mono' (hfm.mul hwm).aestronglyMeasurable ?_
    filter_upwards with y
    change ‖f y * W y‖ ≤ f y + 3 * |f y * U y|
    have hf0 : 0 ≤ f y := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf0]
    unfold W
    linarith only [mul_le_mul_of_nonneg_left (abs_rowPrice_le hq ht₀ (U y)) hf0]
  obtain ⟨hW, heW⟩ := lift_by_rows hJ hJsub hwm hwi
  have hp := areaPrice_integrable hD hS hDs hR hJsub hJ hq ht₀
  have hbound : (∫ y in D, f y * W y) - 1.776 * correctedEntropy D J ≤ areaPrice q t₀ D J := by
    unfold f
    rw [← heW, ← het, ← integral_const_mul, ← integral_sub hW (ht.const_mul _)]
    exact integral_mono (hW.sub (ht.const_mul _)) hp fun z => rowPrice_lower hq ht₀ (hT z)
  have heq (y : ℝ) : f y = l y - v y := (first_length hR (hs y)).1
  have hzero (y : ℝ) : U y = -Real.log (f y) := by
    rw [heq]
    exact (first_length hR (hs y)).2.2
  have hrow (y : ℝ) : 1 - f y * W y ≤ 1.776 * cutPsi 1.776 (f y) := by
    rcases (show 0 ≤ f y from measureReal_nonneg).eq_or_lt with h | h
    · rw [← h]
      norm_num [cutPsi, psi]
    unfold W
    rw [hzero]
    simpa using first_price_ge hq ht₀ h (le_refl (0:ℝ))
  have hc := cutPsi_integrable (δ := volume.restrict D) (by norm_num : (1:ℝ) ≤ 1.776) hfm hfr
  have hsum : (∫ y in D, (1 - f y * W y)) ≤ ∫ y in D, 1.776 * cutPsi 1.776 (f y) :=
    integral_mono ((integrable_const _).sub hwi) (hc.const_mul _) hrow
  rw [integral_sub (integrable_const _) hwi, integral_const, integral_const_mul] at hsum
  simp only [probReal_univ, smul_eq_mul, one_mul] at hsum
  simp_rw [← heq]
  change 1 - areaPrice q t₀ D J ≤ 1.776 * (correctedEntropy D J + (∫ y in D, cutPsi 1.776 (f y)))
  linarith only [hbound, hsum]

/-- Empty coordinate sections are negligible for the area measure, in both
directions. This justifies the single logarithm of a ratio in budget.md. -/
theorem correctedLength_pos_on_sheet (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    ∀ᵐ z ∂sheet D I, 0 < correctedLength (I z.1) ∧
      0 < correctedLength (transverse D I z.2) := by
  have hv : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hh : Measurable (fun x => volume.real (transverse D I x)) := by
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  have hvpos : ∀ᵐ z ∂sheet D I, 0 < volume.real (I z.1) := by
    have hn : MeasurableSet {z : ℝ × ℝ | ¬0 < volume.real (I z.1)} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (hv.comp measurable_fst)).compl
    rw [ae_iff, sheet, Measure.restrict_apply hn]
    refine Measure.measure_prod_null_of_ae_null (hn.inter hI) ?_
    filter_upwards with y
    by_cases h : 0 < volume.real (I y)
    · exact measure_mono_null (show _ ⊆ (∅ : Set ℝ) from fun _ hz => (hz.1 h).elim) measure_empty
    · exact measure_mono_null (show _ ⊆ I y from fun _ hz => hz.2)
        ((measureReal_eq_zero_iff (measure_ne_top_of_subset (hs y) measure_Ioo_lt_top.ne)).mp
          (le_antisymm (not_lt.mp h) measureReal_nonneg))
  have hhpos : ∀ᵐ z ∂sheet D I, 0 < volume.real (transverse D I z.2) := by
    have hn : MeasurableSet {z : ℝ × ℝ | ¬0 < volume.real (transverse D I z.2)} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (hh.comp measurable_snd)).compl
    rw [ae_iff, sheet, Measure.restrict_apply hn, Measure.prod_apply_symm (hn.inter hI)]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero_fun
    filter_upwards with x
    by_cases h : 0 < volume.real (transverse D I x)
    · exact measure_mono_null (show _ ⊆ (∅ : Set ℝ) from fun _ hz => (hz.1 h).elim) measure_empty
    · have he : (volume.restrict D).real {y | x ∈ I y} = 0 := by
        rw [← row_section hI, ← transverse_length hI]
        exact le_antisymm (not_lt.mp h) measureReal_nonneg
      exact measure_mono_null (show _ ⊆ {y | x ∈ I y} from fun _ hz => hz.2)
        ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp he)
  filter_upwards [hvpos, hhpos] with z hv' hh'
  exact ⟨mul_pos hv' (Real.exp_pos _), mul_pos hh' (Real.exp_pos _)⟩

theorem areaPrice_eq_log_ratio (q t₀ : ℝ) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    areaPrice q t₀ D I =
      ∫ z, rowPrice q t₀ (Real.log (correctedLength (transverse D I z.2) /
        correctedLength (I z.1))) ∂sheet D I := by
  apply integral_congr_ae
  filter_upwards [correctedLength_pos_on_sheet (D := D) hs hI] with z hz
  rw [Real.log_div hz.2.ne' hz.1.ne', verticalCost, crossCost, neg_sub_neg]

end JointEntropy

