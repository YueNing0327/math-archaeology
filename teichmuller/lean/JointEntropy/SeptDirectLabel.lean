import JointEntropy.SeptDefs
import JointEntropy.LowCompression
import JointEntropy.LowArea
import JointEntropy.LowDeleteData

/-! On the first-height diagram the paired row still carries the
original label. Only that label changes here: the transverse argument,
the support and the reference measure are identical on the two sides. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Sept
variable {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

/-- The change of vertical label costs at most F times the prefix gap on
the retained length, including on rows of zero length. -/
theorem first_label [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (P : Low.Tariff) :
    let F := fun z : ℝ × ℝ => Low.price P (verticalCost (I z.1)-crossCost U (firstRows I) z)
    Integrable F (sheet U (firstRows I)) ∧
    (∫ z, F z ∂sheet U (firstRows I)) - Low.areaPrice P U (firstRows I) ≤
      ∫ y in U, P.F*firstHeight (I y)*prefixGap (volume.real (I y)) (height (1/6) (I y)) := by
  intro F
  let J := firstRows I
  let G := fun z : ℝ × ℝ => Low.price P (verticalCost (J z.1)-crossCost U J z)
  let f := fun y => prefixGap (volume.real (I y)) (height (1/6) (I y))
  let H := fun y => P.F*f y
  have hj := firstRows_graph hR hs hI
  have hjs (y : ℝ) : J y ⊆ Ioo 0 R := Ioo_subset_Ioo_right (firstHeight_mem hR (hs y)).2
  have hl (y : ℝ) : volume.real (J y) = firstHeight (I y) := (first_length hR (hs y)).1
  obtain ⟨_, hf, _, _, hfi, _⟩ := Low.delete_data (U := U) hR hs hI P
  have hi : Integrable (fun y => volume.real (J y)*H y) (volume.restrict U) := by
    simp_rw [hl]
    exact hfi
  obtain ⟨hh,he⟩ := lift_by_rows hj hjs (show Measurable H from measurable_const.mul hf) hi
  have hg : Integrable G (sheet U J) := Low.areaPrice_integrable hU hS hUs hR hjs hj P
  have hm : AEStronglyMeasurable F (sheet U J) := by
    have hv := ((vertical_data (D := U) hR hs hI).1.comp measurable_fst :
      Measurable (fun z : ℝ × ℝ => verticalCost (I z.1)))
    exact (Low.price_continuous P).comp_aestronglyMeasurable
      (hv.aestronglyMeasurable.sub (cross_data hU hS hUs hR hjs hj).2.1.aestronglyMeasurable)
  have hd (z : ℝ × ℝ) : F z-G z ∈ Icc (0:ℝ) (H z.1) := by
    obtain ⟨h₀,h₁⟩ := Low.delete_gap hR (hs z.1)
    have heq : verticalCost (I z.1)-crossCost U J z -
        (verticalCost (J z.1)-crossCost U J z) = f z.1 := by
      rw [sub_sub_sub_cancel_right]
      exact h₁
    have hle := sub_nonneg.mp (h₀.trans_eq heq.symm)
    exact ⟨sub_nonneg.mpr (Low.price_mono P hle),
      (Low.price_slope_le P hle).trans_eq (congrArg (P.F * ·) heq)⟩
  have hdiff : Integrable (F-G) (sheet U J) :=
    hh.mono_nonneg (hm.sub hg.aestronglyMeasurable)
      (.of_forall fun z => (hd z).1) (.of_forall fun z => (hd z).2)
  have hF : Integrable F (sheet U J) := by simpa only [sub_add_cancel] using hdiff.add hg
  refine ⟨hF, ?_⟩
  change (∫ z, F z ∂sheet U J) - (∫ z, G z ∂sheet U J) ≤ _
  rw [← integral_sub hF hg]
  refine (integral_mono hdiff hh fun z => (hd z).2).trans_eq (he.trans ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  change volume.real (J y)*H y = P.F*firstHeight (I y)*f y
  rw [hl]
  unfold H
  ring

end JointEntropy.Sept
