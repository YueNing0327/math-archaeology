import JointEntropy.CompAreaCost
import JointEntropy.MidSheetIntegral

/-! Frozen row labels need only be integrable after multiplication by
the occupied width. The area term is obtained by Fubini on the original
sheet; no positive lower bound on horizontal or vertical lengths is used. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Comp

theorem tag_eq_log (A : Set ℝ) :
    tag (volume.real A) (delta A) = Real.log (correctedLengthAt 0.173 A) := by
  have h := mid_verticalCost_eq A
  unfold midVerticalCost at h
  unfold tag delta feeAt
  linarith only [h]

variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ} {w : ℝ → ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem frozen_price_integrable (hr : 9 ≤ r) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U)) :
    Integrable (fun z => midRowPrice r (w z.1 - midCrossCost U I z)) (sheet U I) := by
  have hiw := (lift_by_rows hI hs hw hi).1
  have ht := hiw.sub (mid_cross_data hU hS hUs hR hs hI).2.1
  have hl := (mid_row_geometry (δ := volume.restrict U) hR hs hI).2.2.1
  have hone : Integrable (fun _ => (1:ℝ)) (sheet U I) :=
    (lift_by_rows (D := U) (w := fun _ => 1) hI hs measurable_const
      (by simpa only [mul_one] using hl)).1
  refine (hone.add (ht.abs.const_mul 3)).mono'
    ((midRowPrice_continuous hr).comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_midRowPrice_le hr _

omit [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)] in
/-- Evaluate the frozen nonlinear profiles with the true tag, including
zero-length horizontal sections. -/
theorem curve_area
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hF : Integrable (fun z => midRowPrice r (w z.1 - midCrossCost U I z)) (sheet U I)) :
    let g := fun x => curve r w (transverse U I x)
      (tag (volume.real (transverse U I x)) (delta (transverse U I x)))
    Integrable g volume ∧ (∫ x, g x) =
      ∫ z, midRowPrice r (w z.1 - midCrossCost U I z) ∂sheet U I := by
  classical
  intro g
  let F := fun z : ℝ × ℝ => midRowPrice r (w z.1 - midCrossCost U I z)
  let E := {z : ℝ × ℝ | z.2 ∈ I z.1}
  have hi : Integrable (E.indicator F) ((volume.restrict U).prod volume) :=
    (integrable_indicator_iff hI).mpr hF
  have hslice (x : ℝ) : (∫ y in U, E.indicator F (y,x)) = g x := by
    let B := {y | x ∈ I y}
    have hB : MeasurableSet B := measurable_prodMk_right hI
    have he : (fun y => E.indicator F (y,x)) = B.indicator (fun y => F (y,x)) := by
      funext y
      simp only [E, B, indicator_apply, mem_ofPred_eq]
    rw [he, integral_indicator hB, Measure.restrict_restrict hB, inter_comm]
    unfold g curve
    rw [tag_eq_log]
    have hset : U ∩ B = transverse U I x := rfl
    rw [hset]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, midCrossCost, sub_neg_eq_add, add_comm]
  constructor
  · rw [← funext hslice]
    exact hi.integral_prod_right
  · change (∫ x, g x) = ∫ z in E, F z ∂((volume.restrict U).prod volume)
    rw [← integral_indicator hI, integral_prod_symm _ hi, funext hslice]

/-- Integrate the complete compensated bill, splitting the genuine
two-dimensional charge from the cost primitive on the column axis. -/
theorem total_area (hr : 9 ≤ r) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U)) :
    Integrable (fun x => total r w (transverse U I x)) volume ∧
    Integrable (fun x => cost (transverse U I x)) volume ∧
    Integrable (fun z => midRowPrice r (w z.1 - midCrossCost U I z)) (sheet U I) ∧
    (∫ x, total r w (transverse U I x)) =
      (∫ z, midRowPrice r (w z.1 - midCrossCost U I z) ∂sheet U I) +
      ∫ x, cost (transverse U I x) := by
  have hF := frozen_price_integrable hr hU hS hUs hR hs hI hw hi
  have hc := cost_integrable_area hU hS hUs hR hs hI
  obtain ⟨hg, he⟩ := curve_area hI hF
  refine ⟨hg.add hc, hc, hF, ?_⟩
  exact (integral_add hg hc).trans (congrArg (fun a => a + ∫ x, cost (transverse U I x)) he)

end JointEntropy.Comp

