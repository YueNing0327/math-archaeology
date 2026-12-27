import JointEntropy.TenFrozenSplit
import JointEntropy.TenPriceArea
import JointEntropy.TenDeleteData
import JointEntropy.MidDeleteAxis

/-! The change of price when the second layer is deleted from the
bottom-filled diagram. No compression inequality is used in this step. -/
open MeasureTheory Set
namespace JointEntropy.Ten
variable {r R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem mid_delete
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hr : admissible r) :
    frozenPrice r U I - midAreaPrice r U (firstRowsAt 0.173 I) ≤
      (∫ y in U, deleteBill (I y)) +
      (1+0.173+1.867*0.431)*(∫ y in U, height 0.173 (I y)) := by
  let K := bottomRows I
  let J := firstRowsAt 0.173 I
  let l := fun y => volume.real (I y)
  let v := fun y => height 0.173 (I y)
  let W := fun y => removedCost (I y)
  let f := fun y => prefixGap (l y) (v y)
  let P := fun y => 1.431*f y
  let G := fun z : ℝ × ℝ => price r (midVerticalCost (J z.1) - midCrossCost U J z)
  have hd : (0.173 : ℝ) ∈ Icc (1/6) 0.173 := by norm_num
  have hk := bottom_graph hI
  have hks := bottom_bounded hR hs
  have hj := firstRowsAt_graph hd hR hs hI
  have hjs (y : ℝ) : J y ⊆ Ioo 0 R := (first_sub_bottom I y).trans (hks y)
  have hl (y : ℝ) : volume.real (J y) = l y - v y := (mid_first_length hR (hs y)).1
  have hμ : sheet U J ≤ sheet U K :=
    Measure.restrict_mono (fun z hz => first_sub_bottom I z.1 hz) le_rfl
  obtain ⟨hw,hf,hW,hW',hp,_⟩ := mid_delete_data (U := U) hR hs hI
  have hWk : Integrable (fun y => volume.real (K y)*W y) (volume.restrict U) := by
    simp_rw [K, bottom_length]
    exact hW
  have hPj : Integrable (fun y => volume.real (J y)*P y) (volume.restrict U) := by
    simp_rw [hl]
    exact hp
  have hWj : Integrable (fun y => volume.real (J y)*W y) (volume.restrict U) := by
    simp_rw [hl]
    exact hW'
  obtain ⟨hwk,hewk⟩ := lift_by_rows hk hks (w := W) hw hWk
  obtain ⟨hpj,hepj⟩ := lift_by_rows hj hjs (show Measurable P from measurable_const.mul hf) hPj
  have hwj := (lift_by_rows hj hjs (w := W) hw hWj).2
  have hbill : (∫ z, W z.1 ∂sheet U K) - (∫ z, W z.1 ∂sheet U J) +
      (∫ z, P z.1 ∂sheet U J) = ∫ y in U, deleteBill (I y) := by
    rw [hewk, hwj, hepj, ← integral_sub hWk hWj]
    erw [← integral_add (hWk.sub hWj) hPj]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change volume.real (bottomRows I y)*W y - volume.real (J y)*W y +
      volume.real (J y)*P y = v y*W y + (l y-v y)*P y
    rw [bottom_length, hl]
    change l y*W y - (l y-v y)*W y + (l y-v y)*P y = _
    ring
  obtain ⟨hTk,hik,hek⟩ := mid_cross_data hU hS hUs hR hks hk
  obtain ⟨_,hij,hej⟩ := mid_cross_data hU hS hUs hR hjs hj
  obtain ⟨hent,hmono,_,haxis⟩ := mid_delete_axis hU hS hUs hR hs hI
  have hkg : Integrable G (sheet U J) := midAreaPrice_integrable hU hS hUs hR hjs hj hr
  have hrem (z : ℝ × ℝ) : frozenTerm r U I z ≤ W z.1 - midCrossCost U K z :=
    mid_original_price_le hr (hTk z) _
  have hkeep : ∀ᵐ z ∂sheet U J, frozenTerm r U I z - G z ≤ P z.1 +
      1.431*(midCrossCost U J z-midCrossCost U K z) := by
    filter_upwards [hmono] with z hz
    obtain ⟨h₀,h₁⟩ := mid_gap hR (hs z.1)
    change 0 ≤ f z.1 at h₀
    change midVerticalCost (I z.1) - midVerticalCost (J z.1) = f z.1 at h₁
    change midCrossCost U K z ≤ midCrossCost U J z at hz
    have harg : midVerticalCost (J z.1) - midCrossCost U J z ≤
        midVerticalCost (I z.1) - midCrossCost U K z := by linarith only [h₁,h₀,hz]
    refine (price_slope_le hr harg).trans ?_
    unfold P
    linarith only [h₁]
  have he := frozen_split hμ (frozen_integrable hU hS hUs hR hs hI hr) hkg hwk hik hij hpj hrem hkeep
  rw [hbill, hej, hek] at he
  dsimp only [J] at he
  exact he.trans (by linarith only [hent, haxis])

end JointEntropy.Ten
