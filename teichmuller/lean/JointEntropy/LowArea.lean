import JointEntropy.LowDefs
import JointEntropy.LowPrice
import JointEntropy.PriceArea
import JointEntropy.FirstCorrected

/-! Area estimates at d = 1/6 with a common tariff.  All sheet
integrability statements use the weighted lengths, without assuming
integrability of either logarithm on the base. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Low

section Sheets

variable {R S : ℝ} {D : Set ℝ} {I : ℝ → Set ℝ}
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
    (P : Tariff)
    (hi : Integrable w (sheet D I)) :
    Integrable (fun z => price P (w z)) (sheet D I) := by
  refine ((sheet_one hR hs hI).add (hi.abs.const_mul 3)).mono'
    ((price_continuous P).comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_price_le P _

theorem areaPrice_integrable
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (P : Tariff) :
    Integrable (fun z => price P (verticalCost (I z.1) - crossCost D I z)) (sheet D I) := by
  obtain ⟨hm, hi⟩ := vertical_data (D := D) hR hs hI
  have hu := (lift_by_rows hI hs hm hi).1
  exact sheet_price hR hs hI P (hu.sub (cross_data hD hS hDs hR hs hI).2.1)

/-- The deficit of the original diagram before including the first-layer and height-kernel terms. -/
theorem area_original_le
    (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (P : Tariff) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    correctedEntropy D I + (∫ y in D, (psi (l y) -
      l y * positivePrice P.F (2 * Real.log 2 * v y / l y - Real.log (l y)) -
      2 * Real.log 2 * v y)) ≤ 1 - areaPrice P D I := by
  intro l v
  let U := fun y => verticalCost (I y)
  let W := fun y => 1 + U y + positivePrice P.F (U y)
  obtain ⟨hT, ht, het⟩ := cross_data hD hS hDs hR hs hI
  obtain ⟨hm, hu⟩ := vertical_data (D := D) hR hs hI
  obtain ⟨_, _, hl, _, _⟩ := row_geometry (δ := volume.restrict D) hR hs hI
  obtain ⟨_, hw, _⟩ := row_components (δ := volume.restrict D) hR hs hI P.lower
  have hwm : Measurable W :=
    (measurable_const.add hm).add ((positivePrice_continuous P.lower).measurable.comp hm)
  have hwi : Integrable (fun y => l y * W y) (volume.restrict D) := by
    simp only [W, mul_add, mul_one]
    refine (hl.add hu).add ?_
    simp only [U, verticalCost_eq]
    exact hw
  obtain ⟨hW, heW⟩ := lift_by_rows hI hs hwm hwi
  have hp := areaPrice_integrable hD hS hDs hR hs hI P
  have hbound : areaPrice P D I ≤ (∫ y in D, l y * W y) - correctedEntropy D I := by
    unfold l
    rw [← heW, ← het, ← integral_sub hW ht]
    exact integral_mono hp (hW.sub ht) fun z => mid_original_price_le P (hT z) _
  have heq (y : ℝ) : psi (l y) -
      l y * positivePrice P.F (2 * Real.log 2 * v y / l y - Real.log (l y)) -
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
    (P : Tariff) :
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    1 - areaPrice P D (firstRows I) ≤ P.F *
      (correctedEntropy D (firstRows I) + (∫ y in D, cutPsi P.F (l y - v y))) := by
  intro l v
  let J := firstRows I
  let f := fun y => volume.real (J y)
  let U := fun y => verticalCost (J y)
  let W := fun y => price P (U y)
  have hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1} := firstRows_graph hR hs hI
  have hJsub (y : ℝ) : J y ⊆ Ioo 0 R :=
    Ioo_subset_Ioo_right (firstHeight_mem hR (hs y)).2
  obtain ⟨hT, ht, het⟩ := cross_data hD hS hDs hR hJsub hJ
  obtain ⟨hm, hu⟩ := vertical_data (D := D) hR hJsub hJ
  obtain ⟨hfm, _, hf, _, hfr, _⟩ := row_geometry (δ := volume.restrict D) hR hJsub hJ
  have hwm : Measurable W := (price_continuous P).measurable.comp hm
  have hwi : Integrable (fun y => f y * W y) (volume.restrict D) := by
    refine (hf.add (hu.abs.const_mul 3)).mono' (hfm.mul hwm).aestronglyMeasurable ?_
    filter_upwards with y
    change ‖f y * W y‖ ≤ f y + 3 * |f y * U y|
    have hf0 : 0 ≤ f y := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf0]
    unfold W
    linarith only [mul_le_mul_of_nonneg_left (abs_price_le P (U y)) hf0]
  obtain ⟨hW, heW⟩ := lift_by_rows hJ hJsub hwm hwi
  have hp := areaPrice_integrable hD hS hDs hR hJsub hJ P
  have hbound : (∫ y in D, f y * W y) - P.F * correctedEntropy D J ≤ areaPrice P D J := by
    unfold f
    rw [← heW, ← het, ← integral_const_mul, ← integral_sub hW (ht.const_mul _)]
    exact integral_mono (hW.sub (ht.const_mul _)) hp fun z => price_lower P (hT z)
  have heq (y : ℝ) : f y = l y - v y := (first_length hR (hs y)).1
  have hzero (y : ℝ) : U y = -Real.log (f y) := by
    rw [heq]
    exact (first_length hR (hs y)).2.2
  have hrow (y : ℝ) : 1 - f y * W y ≤ P.F * cutPsi P.F (f y) := by
    rcases (show 0 ≤ f y from measureReal_nonneg).eq_or_lt with h | h
    · rw [← h]
      simpa using P.lower
    unfold W
    rw [hzero]
    simpa using mid_first_price_ge P h (le_refl (0:ℝ))
  have hc := cutPsi_integrable (δ := volume.restrict D) P.lower hfm hfr
  have hsum : (∫ y in D, (1 - f y * W y)) ≤ ∫ y in D, P.F * cutPsi P.F (f y) :=
    integral_mono ((integrable_const _).sub hwi) (hc.const_mul _) hrow
  rw [integral_sub (integrable_const _) hwi, integral_const, integral_const_mul] at hsum
  simp only [probReal_univ, smul_eq_mul, one_mul] at hsum
  simp_rw [← heq]
  change 1 - areaPrice P D J ≤ P.F * (correctedEntropy D J + (∫ y in D, cutPsi P.F (f y)))
  linarith only [hbound, hsum]


theorem areaPrice_eq_log_ratio (P : Tariff) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    areaPrice P D I =
      ∫ z, price P (Real.log (correctedLength (transverse D I z.2) /
        correctedLength (I z.1))) ∂sheet D I := by
  apply integral_congr_ae
  filter_upwards [correctedLength_pos_on_sheet (D := D) hs hI] with z hz
  rw [Real.log_div hz.2.ne' hz.1.ne', verticalCost, crossCost, neg_sub_neg]

end Sheets

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R p b h h₂ D s : ℝ}

/-- The first-layer estimate for all tariffs. The 9/8 factor
comes from comparison of the two actual corrected transverse entropies. -/
theorem budget_expand
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (P : Tariff) (hh : 0 ≤ h) :
    let v := fun y => height (1/6) (I y)
    let l := fun y => volume.real (I y)
    D*b^2 + (∫ y in U, rowTerm P.F h s (l y) (v y)) +
      ((1 - 9/8*P.F*h) * correctedEntropy U I - h₂ * rawT2 b p (volume.restrict U) v)
       ≤ planeBalance P p b h h₂ D s U I := by
  intro v l
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hc := first_corrected hU hS hUs hR hs hI
  have ho := area_original_le hU hS hUs hR hs hI P
  have hf := area_first_ge hU hS hUs hR hs hI P
  let original := fun y => psi (l y) -
    l y * positivePrice P.F (2*Real.log 2*v y/l y - Real.log (l y)) - 2*Real.log 2*v y
  let first := fun y => cutPsi P.F (l y-v y)
  obtain ⟨hi, hj, hk⟩ := row_components (δ := volume.restrict U) hR hs hI P.lower
  have hv : Integrable v (volume.restrict U) :=
    (row_data (δ := volume.restrict U) hR hs hI P.lower h s).2.1
  have hi' : Integrable original (volume.restrict U) :=
    (hi.sub hj).sub (hv.const_mul (2*Real.log 2))
  have hk' : Integrable first (volume.restrict U) := hk
  have heq : (∫ y in U, rowTerm P.F h s (l y) (v y)) =
      (∫ y in U, original y) - P.F*h*(∫ y in U, first y) + s*(∫ y in U, v y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi' (hk'.const_mul _), ← integral_add
        (show Integrable (fun y => original y - P.F*h*first y) (volume.restrict U) from
          hi'.sub (hk'.const_mul _)) (hv.const_mul _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [original, first, rowTerm]
    ring
  change correctedEntropy U I + (∫ y in U, original y) ≤ 1 - areaPrice P U I at ho
  change 1 - areaPrice P U (firstRows I) ≤ P.F *
    (correctedEntropy U (firstRows I) + (∫ y in U, first y)) at hf
  rw [heq]
  change _ ≤ 1 - areaPrice P U I - h * (1 - areaPrice P U (firstRows I)) +
    D*b^2 - h₂ * rawT2 b p (volume.restrict U) v + s * (∫ y in U, v y)
  linarith only [ho, mul_le_mul_of_nonneg_left hf hh,
    mul_le_mul_of_nonneg_left hc (mul_nonneg (zero_le_one.trans P.lower) hh)]

end JointEntropy.Low
