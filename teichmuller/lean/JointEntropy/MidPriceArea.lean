import JointEntropy.MidSheetIntegral
import JointEntropy.MidRowPrice
import JointEntropy.PriceArea

/-! The two prices on a common true sheet in the middle-dimensional estimate. No positive lower
bound on the lengths and no separate integrability of their logarithms under
the base measure are assumed. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

/-- The argument is log Lⱼ - log Lᵢ on the occupied sheet. -/
def midAreaPrice (r : ℝ) (D : Set ℝ) (I : ℝ → Set ℝ) : ℝ :=
  ∫ z, midRowPrice r (midVerticalCost (I z.1) - midCrossCost D I z) ∂sheet D I

variable {r R S : ℝ} {D : Set ℝ} {I : ℝ → Set ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

private theorem mid_area_d : (0.173:ℝ) ∈ Icc (1/6:ℝ) 0.173 := by norm_num

private theorem sheet_one (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun _ => (1:ℝ)) (sheet D I) := by
  obtain ⟨_, _, hi, _⟩ := mid_row_geometry (δ := volume.restrict D) hR hs hI
  exact (lift_by_rows (D := D) (w := fun _ => 1) hI hs measurable_const
    (by simpa only [mul_one] using hi)).1

private theorem sheet_price {w : ℝ × ℝ → ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r)
    (hi : Integrable w (sheet D I)) :
    Integrable (fun z => midRowPrice r (w z)) (sheet D I) := by
  refine ((sheet_one hR hs hI).add (hi.abs.const_mul 3)).mono'
    ((midRowPrice_continuous hr).comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_midRowPrice_le hr _

theorem midAreaPrice_integrable
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) :
    Integrable (fun z => midRowPrice r (midVerticalCost (I z.1) - midCrossCost D I z)) (sheet D I) := by
  obtain ⟨hm, hi⟩ := mid_vertical_data (D := D) hR hs hI
  have hu := (lift_by_rows hI hs hm hi).1
  exact sheet_price hR hs hI hr (hu.sub (mid_cross_data hD hS hDs hR hs hI).2.1)

/-- The deficit of the original diagram: positive-side estimate,
before including the first-layer and height-kernel terms. -/
theorem mid_area_original_le
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) :
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    correctedEntropyAt 0.173 D I + (∫ y in D, (psi (l y) -
      l y * positivePrice 1.377 (2 * Real.log 2 * v y / l y - Real.log (l y)) -
      2 * Real.log 2 * v y)) ≤ 1 - midAreaPrice r D I := by
  intro l v
  let U := fun y => midVerticalCost (I y)
  let W := fun y => 1 + U y + positivePrice 1.377 (U y)
  obtain ⟨hT, ht, het⟩ := mid_cross_data hD hS hDs hR hs hI
  obtain ⟨hm, hu⟩ := mid_vertical_data (D := D) hR hs hI
  obtain ⟨_, _, hl, _, _⟩ := mid_row_geometry (δ := volume.restrict D) hR hs hI
  obtain ⟨_, hw, _⟩ := mid_row_components (δ := volume.restrict D) hR hs hI (by norm_num : (1:ℝ) ≤ 1.377)
  have hwm : Measurable W :=
    (measurable_const.add hm).add ((positivePrice_continuous (by norm_num : (1:ℝ) ≤ 1.377)).measurable.comp hm)
  have hwi : Integrable (fun y => l y * W y) (volume.restrict D) := by
    simp only [W, mul_add, mul_one]
    refine (hl.add hu).add ?_
    simp only [U, mid_verticalCost_eq]
    exact hw
  obtain ⟨hW, heW⟩ := lift_by_rows hI hs hwm hwi
  have hp := midAreaPrice_integrable hD hS hDs hR hs hI hr
  have hbound : midAreaPrice r D I ≤ (∫ y in D, l y * W y) - correctedEntropyAt 0.173 D I := by
    unfold l
    rw [← heW, ← het, ← integral_sub hW ht]
    exact integral_mono hp (hW.sub ht) fun z => mid_original_price_le hr (hT z) _
  have heq (y : ℝ) : psi (l y) -
      l y * positivePrice 1.377 (2 * Real.log 2 * v y / l y - Real.log (l y)) -
      2 * Real.log 2 * v y = 1 - l y * W y := by
    have h := corrected_section_at mid_area_d (I y)
    change l y * U y = -l y * Real.log (l y) + 2 * Real.log 2 * v y at h
    have hU : 2 * Real.log 2 * v y / l y - Real.log (l y) = U y := (mid_verticalCost_eq _).symm
    rw [hU, psi]
    unfold W
    linarith only [h]
  simp_rw [heq]
  rw [integral_sub (integrable_const _) hwi, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  linarith only [hbound]

/-- The first-layer upper bound. The two prices are evaluated on the same
compressed diagram, not on a separately chosen family of intervals. -/
theorem mid_area_first_ge
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hr : 9 ≤ r) :
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    1 - midAreaPrice r D (firstRowsAt 0.173 I) ≤ 1.377 *
      (correctedEntropyAt 0.173 D (firstRowsAt 0.173 I) + (∫ y in D, cutPsi 1.377 (l y - v y))) := by
  intro l v
  let J := firstRowsAt 0.173 I
  let f := fun y => volume.real (J y)
  let U := fun y => midVerticalCost (J y)
  let W := fun y => midRowPrice r (U y)
  have hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1} := firstRowsAt_graph mid_area_d hR hs hI
  have hJsub (y : ℝ) : J y ⊆ Ioo 0 R :=
    Ioo_subset_Ioo_right (firstHeightAt_mem mid_area_d hR (hs y)).2
  obtain ⟨hT, ht, het⟩ := mid_cross_data hD hS hDs hR hJsub hJ
  obtain ⟨hm, hu⟩ := mid_vertical_data (D := D) hR hJsub hJ
  obtain ⟨hfm, _, hf, _, hfr, _⟩ := mid_row_geometry (δ := volume.restrict D) hR hJsub hJ
  have hwm : Measurable W := (midRowPrice_continuous hr).measurable.comp hm
  have hwi : Integrable (fun y => f y * W y) (volume.restrict D) := by
    refine (hf.add (hu.abs.const_mul 3)).mono' (hfm.mul hwm).aestronglyMeasurable ?_
    filter_upwards with y
    change ‖f y * W y‖ ≤ f y + 3 * |f y * U y|
    have hf0 : 0 ≤ f y := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf0]
    unfold W
    linarith only [mul_le_mul_of_nonneg_left (abs_midRowPrice_le hr (U y)) hf0]
  obtain ⟨hW, heW⟩ := lift_by_rows hJ hJsub hwm hwi
  have hp := midAreaPrice_integrable hD hS hDs hR hJsub hJ hr
  have hbound : (∫ y in D, f y * W y) - 1.377 * correctedEntropyAt 0.173 D J ≤ midAreaPrice r D J := by
    unfold f
    rw [← heW, ← het, ← integral_const_mul, ← integral_sub hW (ht.const_mul _)]
    exact integral_mono (hW.sub (ht.const_mul _)) hp fun z => midRowPrice_lower hr (hT z)
  have heq (y : ℝ) : f y = l y - v y := (mid_first_length hR (hs y)).1
  have hzero (y : ℝ) : U y = -Real.log (f y) := by
    rw [heq]
    exact (mid_first_length hR (hs y)).2.2
  have hrow (y : ℝ) : 1 - f y * W y ≤ 1.377 * cutPsi 1.377 (f y) := by
    rcases (show 0 ≤ f y from measureReal_nonneg).eq_or_lt with h | h
    · rw [← h]
      norm_num [cutPsi, psi]
    unfold W
    rw [hzero]
    simpa using mid_first_price_ge hr h (le_refl (0:ℝ))
  have hc := cutPsi_integrable (δ := volume.restrict D) (by norm_num : (1:ℝ) ≤ 1.377) hfm hfr
  have hsum : (∫ y in D, (1 - f y * W y)) ≤ ∫ y in D, 1.377 * cutPsi 1.377 (f y) :=
    integral_mono ((integrable_const _).sub hwi) (hc.const_mul _) hrow
  rw [integral_sub (integrable_const _) hwi, integral_const, integral_const_mul] at hsum
  simp only [probReal_univ, smul_eq_mul, one_mul] at hsum
  simp_rw [← heq]
  change 1 - midAreaPrice r D J ≤ 1.377 * (correctedEntropyAt 0.173 D J + (∫ y in D, cutPsi 1.377 (f y)))
  linarith only [hbound, hsum]


/-- The signs of corrected lengths agree for all displacements, so the
null-section lemma does not depend on the prefix price. -/
theorem midAreaPrice_eq_log_ratio (r : ℝ) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    midAreaPrice r D I =
      ∫ z, midRowPrice r (Real.log (correctedLengthAt 0.173 (transverse D I z.2) /
        correctedLengthAt 0.173 (I z.1))) ∂sheet D I := by
  have hpos (A : Set ℝ) (ha : 0 < correctedLength A) : 0 < correctedLengthAt 0.173 A :=
    mul_pos (pos_of_mul_pos_left ha (Real.exp_pos _).le) (Real.exp_pos _)
  apply integral_congr_ae
  filter_upwards [correctedLength_pos_on_sheet (D := D) hs hI] with z hz
  rw [Real.log_div (hpos _ hz.2).ne' (hpos _ hz.1).ne', midVerticalCost, midCrossCost, neg_sub_neg]

end JointEntropy
