import JointEntropy.LowDefs
import JointEntropy.PairFinish
import JointEntropy.LowPrice

/-! Pairing with the geometry of the one-sixth displacement. The second
sheet has compressed support but keeps the *original* vertical label. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Low

variable {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ} {w : ℝ → ℝ}

section Integrability
variable [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

private theorem label_integrable (P : Tariff) (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hw : Measurable w) (hi : Integrable (fun y => volume.real (I y)*w y) (volume.restrict U)) :
    Integrable (fun z => price P (w z.1 - crossCost U I z)) (sheet U I) := by
  have hiw := (lift_by_rows hI hs hw hi).1
  have ht := hiw.sub (cross_data hU hS hUs hR hs hI).2.1
  have hl := (row_geometry (δ := volume.restrict U) hR hs hI).2.2.1
  have hone : Integrable (fun _ => (1:ℝ)) (sheet U I) :=
    (lift_by_rows (D := U) (w := fun _ => 1) hI hs measurable_const
      (by simpa only [mul_one] using hl)).1
  refine (hone.add (ht.abs.const_mul 3)).mono'
    ((price_continuous P).comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_price_le P _

theorem frozen_integrable (hU : MeasurableSet U)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (P : Tariff) :
    Integrable (fun z => price P (verticalCost (I z.1) - crossCost U (bottomRows I) z))
      (sheet U (bottomRows I)) := by
  obtain ⟨hw,hi⟩ := vertical_data (D := U) hR hs hI
  apply label_integrable P hU hS hUs hR (bottom_bounded hR hs) (bottom_graph hI) hw
  simp_rw [bottom_length]
  exact hi

end Integrability

private theorem tag_eq_log (A : Set ℝ) :
    Pairing.tag (volume.real A) (feeAt (1/6) A) = Real.log (correctedLength A) := by
  have h := verticalCost_eq A
  unfold verticalCost at h
  unfold Pairing.tag Comp.tag feeAt
  linarith only [h]

/-- Fubini for the paired bill at a frozen label. This identity also
covers columns with zero measure, without a logarithm bound there. -/
theorem paired_area (Q : Pairing.Plan) (hq : Q.d = 1/6) (P : Tariff)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hF : Integrable (fun z => price P (w z.1 - crossCost U I z)) (sheet U I)) :
    let g := fun x => Pairing.total Q (price P) w (transverse U I x)
    Integrable g volume ∧ (∫ x, g x) =
      ∫ z, price P (w z.1 - crossCost U I z) ∂sheet U I := by
  classical
  intro g
  let F := fun z : ℝ × ℝ => price P (w z.1 - crossCost U I z)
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
    unfold g Pairing.total Pairing.bill Pairing.curve
    rw [hq, tag_eq_log]
    have hset : U ∩ B = transverse U I x := rfl
    rw [hset]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, crossCost, sub_neg_eq_add, add_comm]
  constructor
  · rw [← funext hslice]
    exact hi.integral_prod_right
  · change (∫ x, g x) = ∫ z in E, F z ∂((volume.restrict U).prod volume)
    rw [← integral_indicator hI, integral_prod_symm _ hi, funext hslice]

/-- Finite row range is the only finiteness condition on labels. Pairing
charges at most the smaller of the row length and 12 log(2) times its
second height. -/
theorem compressed {P : Tariff} {μ : ℝ} (hμ : 0 ≤ μ)
    (hc : Pairing.Controlled
      (⟨1/6, P.F-1, μ, by norm_num, sub_nonneg.mpr P.lower, hμ⟩ : Pairing.Plan)
      (price P) (offset P))
    (hU : MeasurableSet U) (hlen : volume U = 1)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite) :
    areaPrice P U I - frozenPrice P U I ≤
      μ * (∫ y in U, min (volume.real (I y)) (12*Real.log 2*height (1/6) (I y))) := by
  let Q : Pairing.Plan := ⟨1/6, P.F-1, μ, by norm_num, sub_nonneg.mpr P.lower, hμ⟩
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hu : volume U ≠ ⊤ := by rw [hlen]; simp
  obtain ⟨hw,hi⟩ := vertical_data (D := U) hR hs hI
  have ha := label_integrable P hU hS hUs hR hs hI hw hi
  have hb := frozen_integrable hU hS hUs hR hs hI P
  have h := Pairing.paired_compression (P := Q) (φ := price P) (m := offset P)
    (w := fun y => verticalCost (I y)) hc (by norm_num [Q]) hU hu hI hs hf
    (Pairing.finite_labels hu hI hf verticalCost)
  rw [(paired_area (w := fun y => verticalCost (I y)) Q rfl P hI ha).2, (paired_area (w := fun y => verticalCost (I y)) Q rfl P (bottom_graph hI) hb).2] at h
  simp only [Q] at h
  rw [show 2*Real.log 2/(1/6) = 12*Real.log 2 by ring] at h
  rw [sub_le_iff_le_add', areaPrice, frozenPrice]
  exact h

end JointEntropy.Low
