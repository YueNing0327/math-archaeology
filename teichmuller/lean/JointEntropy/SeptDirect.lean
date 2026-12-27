import JointEntropy.SeptDirectLabel
import JointEntropy.SeptPull

/-! Direct comparison on the first layer. The original labels appear
on both sides of the unequal-row estimate. Their replacement costs one
prefix-gap term on the retained segment, and no second movement fee. -/
open MeasureTheory Set
namespace JointEntropy.Sept

theorem direct_bound {q R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    (hU : MeasurableSet U) (hlen : volume U = 1)
    (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hq : admissible q) :
    Low.areaPrice (tariff hq) U I - Low.areaPrice (tariff hq) U (firstRows I) ≤
      ∫ y in U, fee (verticalCost (I y)) (volume.real (I y)) (height (1/6) (I y)) +
        1.776*firstHeight (I y)*prefixGap (volume.real (I y)) (height (1/6) (I y)) := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hu : volume U ≠ ⊤ := by rw [hlen]; simp
  have ha := Low.areaPrice_integrable hU hS hUs hR hs hI (tariff hq)
  obtain ⟨hb,hgap⟩ := first_label hU hS hUs hR hs hI (tariff hq)
  have h := direct_rows hq hU hlen hI hs hf
  dsimp only at h
  rw [(Low.paired_area (w := fun y => verticalCost (I y)) chargePlan rfl (tariff hq) hI ha).2,
    (Low.paired_area (w := fun y => verticalCost (I y)) chargePlan rfl (tariff hq)
      (firstRows_graph hR hs hI) hb).2] at h
  have hfee := Pairing.finite_labels hu hI hf
    (fun A => fee (verticalCost A) (volume.real A) (height (1/6) A))
  have hkeep := Pairing.finite_labels hu hI hf
    (fun A => 1.776*firstHeight A*prefixGap (volume.real A) (height (1/6) A))
  rw [integral_add hfee.integrable hkeep.integrable]
  change Low.areaPrice (tariff hq) U I ≤ _ at h
  rw [show (tariff hq).F = 1.776 by rfl] at hgap
  linarith only [h, hgap]

end JointEntropy.Sept
