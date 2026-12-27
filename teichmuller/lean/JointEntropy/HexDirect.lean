import JointEntropy.HexDirectLabel
import JointEntropy.HexPull

/-! Direct six-dimensional comparison. The first two terms are paid
during matching with the old labels. The last term is paid once to switch
to the actual first-layer label on the retained length. -/
open MeasureTheory Set
namespace JointEntropy.Hex

theorem direct_bound {R M p z b : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    (hU : MeasurableSet U) (hlen : volume U = 1)
    (_hS : 0 ≤ M) (_hUs : U ⊆ Ioo 0 M) (_hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hg : 0 ≤ g p z) (hen : Energy p z b) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : Grid.Six.badWidth U I = b) :
    areaPrice U I - areaPrice U (firstRowsAt 0.157 I) ≤
      (∫ y in U, if 0 < height 0.157 (I y) then
        allow p z b (verticalCost (I y)) (volume.real (I y)) (height 0.157 (I y)) else 0) +
      (∫ x, g p z * feeAt 0.157 (transverse U I x)) +
      ∫ y in U, 2.0472*(volume.real (I y)-height 0.157 (I y)) *
        prefixGap (volume.real (I y)) (height 0.157 (I y)) := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hw : (range (fun y => verticalCost (I y))).Finite := by
    refine (hf.image verticalCost).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨I y, mem_range_self _, rfl⟩
  have ha := label_integrable hU hs hI hf (label_measurable hI hf verticalCost) hw
  obtain ⟨hj,hgap⟩ := first_label hU hs hI hf
  have h := direct_rows hg hen hb hU hlen hI hs hf he
  dsimp only at h
  rw [(paired_area (w := fun y => verticalCost (I y)) hI ha).2,
    (paired_area (w := fun y => verticalCost (I y)) (first_graph hI hf) hj).2] at h
  change areaPrice U I ≤ _ at h
  linarith only [h, hgap]

end JointEntropy.Hex
