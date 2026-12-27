import JointEntropy.LowDefs
import JointEntropy.MidDeleteData

/-! The loss from changing the frozen vertical cost to the cost of the
compressed first row, with integrability also for arbitrarily short rows. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Low

theorem delete_gap {A : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) :
    let g := prefixGap (volume.real A) (height (1/6) A)
    0 ≤ g ∧ verticalCost A - verticalCost (Ioo 0 (firstHeight A)) = g := by
  intro g
  have hl : 0 ≤ volume.real A := measureReal_nonneg
  have hv : height (1/6) A ∈ Icc 0 (volume.real A / 2) := by
    obtain ⟨h₁, h₂⟩ := height_at_bounds (by norm_num : (1/6:ℝ) ∈ Icc (1/6) 0.173) A
    refine ⟨h₁, h₂.trans_eq ?_⟩
    have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
    field_simp
  refine ⟨(mid_gap_bounds hl hv).1, ?_⟩
  rw [verticalCost_eq A, (first_length hR hs).2.2, firstHeight]
  unfold g prefixGap
  rcases hl.eq_or_lt with h | h
  · have hz : height (1/6) A = 0 := by linarith only [hv.1, hv.2, h]
    rw [hz]
    simp [← h]
  have hpos : 0 < volume.real A - height (1/6) A := by linarith only [h,hv.2]
  have he : 1-height (1/6) A / volume.real A =
      (volume.real A - height (1/6) A) / volume.real A := by
    rw [sub_div, div_self h.ne']
  rw [he, Real.log_div hpos.ne' h.ne']
  ring

theorem delete_data {U : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ}
    [IsProbabilityMeasure ((volume:Measure ℝ).restrict U)]
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (P : Tariff) :
    let ν := volume.restrict U
    let l := fun y => volume.real (I y)
    let v := fun y => height (1/6) (I y)
    let W := fun y => removedCost P (I y)
    let f := fun y => prefixGap (l y) (v y)
    Measurable W ∧ Measurable f ∧ Integrable (fun y => l y * W y) ν ∧
    Integrable (fun y => (l y-v y)*W y) ν ∧
    Integrable (fun y => (l y-v y)*(P.F*f y)) ν ∧
    Integrable (fun y => deleteBill P (I y)) ν := by
  intro ν l v W f
  obtain ⟨hl, hm, hli, _, hR', hv⟩ := row_geometry (δ := volume.restrict U) hR hs hI
  obtain ⟨hM, hu⟩ := vertical_data (D := U) hR hs hI
  obtain ⟨_, hw, _⟩ := row_components (δ := volume.restrict U) hR hs hI
    P.lower
  have hW : Measurable W :=
    (measurable_const.add hM).add ((positivePrice_continuous
      P.lower).measurable.comp hM)
  have hf : Measurable f :=
    (measurable_const.sub (hm.div hl)).log.add (measurable_const.mul (hm.div hl))
  have hwi : Integrable (fun y => l y * W y) ν := by
    simp only [W, removedCost, mul_add, mul_one]
    refine (hli.add hu).add ?_
    simp only [verticalCost_eq]
    exact hw
  have hvl (y : ℝ) : v y ≤ l y := (hv y).2.trans (half_le_self (hR' y).1)
  have hwi' : Integrable (fun y => (l y-v y) * W y) ν := by
    refine hwi.norm.mono' ((hl.sub hm).mul hW).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, norm_mul, Real.norm_eq_abs (l y - v y), Real.norm_eq_abs (l y),
      abs_of_nonneg (sub_nonneg.mpr (hvl y)), abs_of_nonneg (hR' y).1]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (hv y).1) (norm_nonneg _)
  have hfi : Integrable (fun y => (l y-v y) * (P.F*f y)) ν := by
    refine Integrable.of_bound ((hl.sub hm).mul (measurable_const.mul hf)).aestronglyMeasurable
      (R * (P.F*Real.log 2)) ?_
    filter_upwards with y
    obtain ⟨hf₀,hf₁⟩ := mid_gap_bounds (hR' y).1 (hv y)
    have h₀ := sub_nonneg.mpr (hvl y)
    have h₁ : 0 ≤ P.F*f y := mul_nonneg (zero_le_one.trans P.lower) hf₀
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ h₁)]
    exact mul_le_mul ((sub_le_self _ (hv y).1).trans (hR' y).2)
      (mul_le_mul_of_nonneg_left hf₁ (zero_le_one.trans P.lower)) h₁ hR
  refine ⟨hW,hf,hwi,hwi',hfi, ?_⟩
  have he : (fun y => deleteBill P (I y)) =
      fun y => (l y * W y - (l y-v y) * W y) + (l y-v y) * (P.F*f y) := by
    funext y
    change v y * W y + (l y-v y) * (P.F*f y) = _
    ring
  rw [he]
  exact (hwi.sub hwi').add hfi

end JointEntropy.Low
