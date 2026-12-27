import JointEntropy.HexPullRows
import JointEntropy.HexSuper

namespace JointEntropy.Hex
open MeasureTheory Set
open scoped Classical

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R p z b : ℝ}

/-- Direct comparison with the first rows and a single charge for
each source column. The per-row allowance vanishes on unchanged rows. -/
theorem direct_rows (hg : 0 ≤ g p z) (hen : Energy p z b) (hb : b ∈ Ioc (0:ℝ) 1)
    (hU : MeasurableSet U) (hlen : volume U = 1)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (he : Grid.Six.badWidth U I = b) :
    let F := Pairing.total chargePlan price (fun y => verticalCost (I y))
    (∫ x, F (transverse U I x)) ≤ (∫ x, F (transverse U (firstRowsAt 0.157 I) x)) +
      (∫ y in U, if 0 < height 0.157 (I y) then
        allow p z b (verticalCost (I y)) (volume.real (I y)) (height 0.157 (I y)) else 0) +
      ∫ x, g p z * feeAt 0.157 (transverse U I x) := by
  intro F
  have hu : volume U ≠ ⊤ := by simp [hlen]
  have h0 : F ∅ = 0 := by simp [F, Pairing.total, Pairing.bill, Pairing.curve]
  have hw := Pairing.finite_labels hu hI hf verticalCost
  refine pull_charged_rows F (fun X => if 0 < height 0.157 X then
    allow p z b (verticalCost X) (volume.real X) (height 0.157 X) else 0)
    (fun X hx => by simp [hx]) hg hb.1 hU hu hI hs hf he h0 ?_
  intro A B C S X hA hB hC hS hab hd has hba hsU hsub hX hXR hv hsame
  have hle : volume.real (B ∪ C) ≤ 1 :=
    (measureReal_mono hsub hu).trans_eq (by simp [Measure.real, hlen])
  obtain ⟨hex, _, hm, hmr, hmA, hvr⟩ := missing hX hXR
  rw [firstHeightAt, hex, ite_eq_left hv]
  exact total_pair hg hen hb hA hB hC hS hab hd has hba (measure_ne_top_of_subset hsU hu)
    (measure_ne_top_of_subset hsub hu) hle (hw.mono_set hsub)
    (fun y hy => congrArg verticalCost (hsame y hy)) (verticalCost_row X) hv hm hmr hmA hvr

end JointEntropy.Hex
