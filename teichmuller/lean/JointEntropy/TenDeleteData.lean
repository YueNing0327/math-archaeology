import JointEntropy.TenFrozen
import JointEntropy.MidDeleteData

/-! The loss from changing the frozen vertical cost to the cost of the
compressed first row, with integrability also for arbitrarily short rows. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten

theorem mid_delete_data {U : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ}
    [IsProbabilityMeasure ((volume:Measure ℝ).restrict U)]
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    let ν := volume.restrict U
    let l := fun y => volume.real (I y)
    let v := fun y => height 0.173 (I y)
    let W := fun y => removedCost (I y)
    let f := fun y => prefixGap (l y) (v y)
    Measurable W ∧ Measurable f ∧ Integrable (fun y => l y * W y) ν ∧
    Integrable (fun y => (l y-v y)*W y) ν ∧
    Integrable (fun y => (l y-v y)*(1.431*f y)) ν ∧
    Integrable (fun y => deleteBill (I y)) ν := by
  intro ν l v W f
  obtain ⟨hl, hm, hli, _, hR', hv⟩ := mid_row_geometry (δ := volume.restrict U) hR hs hI
  obtain ⟨hM, hu⟩ := mid_vertical_data (D := U) hR hs hI
  obtain ⟨_, hw, _⟩ := mid_row_components (δ := volume.restrict U) hR hs hI
    (by norm_num : (1:ℝ) ≤ 1.431)
  have hW : Measurable W :=
    (measurable_const.add hM).add ((positivePrice_continuous
      (by norm_num : (1:ℝ) ≤ 1.431)).measurable.comp hM)
  have hf : Measurable f :=
    (measurable_const.sub (hm.div hl)).log.add (measurable_const.mul (hm.div hl))
  have hwi : Integrable (fun y => l y * W y) ν := by
    simp only [W, removedCost, mul_add, mul_one]
    refine (hli.add hu).add ?_
    simp only [mid_verticalCost_eq]
    exact hw
  have hvl (y : ℝ) : v y ≤ l y := (hv y).2.trans (half_le_self (hR' y).1)
  have hwi' : Integrable (fun y => (l y-v y) * W y) ν := by
    refine hwi.norm.mono' ((hl.sub hm).mul hW).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, norm_mul, Real.norm_eq_abs (l y - v y), Real.norm_eq_abs (l y),
      abs_of_nonneg (sub_nonneg.mpr (hvl y)), abs_of_nonneg (hR' y).1]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (hv y).1) (norm_nonneg _)
  have hfi : Integrable (fun y => (l y-v y) * (1.431*f y)) ν := by
    refine Integrable.of_bound ((hl.sub hm).mul (measurable_const.mul hf)).aestronglyMeasurable
      (R * (1.431*Real.log 2)) ?_
    filter_upwards with y
    obtain ⟨hf₀,hf₁⟩ := mid_gap_bounds (hR' y).1 (hv y)
    have h₀ := sub_nonneg.mpr (hvl y)
    have h₁ : 0 ≤ 1.431*f y := mul_nonneg (by norm_num) hf₀
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ h₁)]
    exact mul_le_mul ((sub_le_self _ (hv y).1).trans (hR' y).2)
      (mul_le_mul_of_nonneg_left hf₁ (by norm_num)) h₁ hR
  refine ⟨hW,hf,hwi,hwi',hfi, ?_⟩
  have he : (fun y => deleteBill (I y)) =
      fun y => (l y * W y - (l y-v y) * W y) + (l y-v y) * (1.431*f y) := by
    funext y
    change v y * W y + (l y-v y) * (1.431*f y) = _
    ring
  rw [he]
  exact (hwi.sub hwi').add hfi

end JointEntropy.Ten
