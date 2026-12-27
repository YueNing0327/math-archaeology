import JointEntropy.LowDeleteAxis
import JointEntropy.LowDeleteData
import JointEntropy.LowDeleteSplit
import JointEntropy.LowPrice
import JointEntropy.LowArea
import JointEntropy.LowCompression

/-! The change of price when the second layer is deleted from the
bottom-filled diagram. No compression inequality is used in this step. -/
open MeasureTheory Set
namespace JointEntropy.Low
variable {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem delete_bound
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (P : Tariff) :
    frozenPrice P U I - areaPrice P U (firstRows I) ≤
      (∫ y in U, deleteBill P (I y)) +
      (1+1/6+1.86*(P.F-1))*(∫ y in U, height (1/6) (I y)) := by
  let K := bottomRows I
  let J := firstRows I
  let l := fun y => volume.real (I y)
  let v := fun y => height (1/6) (I y)
  let W := fun y => removedCost P (I y)
  let f := fun y => prefixGap (l y) (v y)
  let H := fun y => P.F*f y
  let G := fun z : ℝ × ℝ => price P (verticalCost (J z.1) - crossCost U J z)
  have hk := bottom_graph hI
  have hks := bottom_bounded hR hs
  have hj := firstRows_graph hR hs hI
  have hjs (y : ℝ) : J y ⊆ Ioo 0 R := (first_sub_bottom I y).trans (hks y)
  have hl (y : ℝ) : volume.real (J y) = l y - v y := (first_length hR (hs y)).1
  have hμ : sheet U J ≤ sheet U K :=
    Measure.restrict_mono (fun z hz => first_sub_bottom I z.1 hz) le_rfl
  obtain ⟨hw,hf,hW,hW',hp,_⟩ := delete_data (U := U) hR hs hI P
  have hWk : Integrable (fun y => volume.real (K y)*W y) (volume.restrict U) := by
    simp_rw [K, bottom_length]
    exact hW
  have hPj : Integrable (fun y => volume.real (J y)*H y) (volume.restrict U) := by
    simp_rw [hl]
    exact hp
  have hWj : Integrable (fun y => volume.real (J y)*W y) (volume.restrict U) := by
    simp_rw [hl]
    exact hW'
  obtain ⟨hwk,hewk⟩ := lift_by_rows hk hks (w := W) hw hWk
  obtain ⟨hpj,hepj⟩ := lift_by_rows hj hjs (show Measurable H from measurable_const.mul hf) hPj
  have hwj := (lift_by_rows hj hjs (w := W) hw hWj).2
  have hbill : (∫ z, W z.1 ∂sheet U K) - (∫ z, W z.1 ∂sheet U J) +
      (∫ z, H z.1 ∂sheet U J) = ∫ y in U, deleteBill P (I y) := by
    rw [hewk, hwj, hepj, ← integral_sub hWk hWj]
    erw [← integral_add (hWk.sub hWj) hPj]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change volume.real (bottomRows I y)*W y - volume.real (J y)*W y +
      volume.real (J y)*H y = v y*W y + (l y-v y)*H y
    rw [bottom_length, hl]
    change l y*W y - (l y-v y)*W y + (l y-v y)*H y = _
    ring
  obtain ⟨hTk,hik,hek⟩ := cross_data hU hS hUs hR hks hk
  obtain ⟨_,hij,hej⟩ := cross_data hU hS hUs hR hjs hj
  obtain ⟨hent,hmono,_,haxis⟩ := delete_axis hU hS hUs hR hs hI
  have hkg : Integrable G (sheet U J) := areaPrice_integrable hU hS hUs hR hjs hj P
  have hrem (z : ℝ × ℝ) : price P (verticalCost (I z.1) - crossCost U K z) ≤ W z.1 - crossCost U K z :=
    mid_original_price_le P (hTk z) _
  have hkeep : ∀ᵐ z ∂sheet U J, price P (verticalCost (I z.1) - crossCost U K z) - G z ≤ H z.1 +
      P.F*(crossCost U J z-crossCost U K z) := by
    filter_upwards [hmono] with z hz
    obtain ⟨h₀,h₁⟩ := delete_gap hR (hs z.1)
    change 0 ≤ f z.1 at h₀
    change verticalCost (I z.1) - verticalCost (J z.1) = f z.1 at h₁
    change crossCost U K z ≤ crossCost U J z at hz
    have harg : verticalCost (J z.1) - crossCost U J z ≤
        verticalCost (I z.1) - crossCost U K z := by linarith only [h₁,h₀,hz]
    refine (price_slope_le P harg).trans ?_
    unfold H
    linarith only [congrArg (fun x => P.F*x) h₁]
  have he := frozen_split hμ (frozen_integrable hU hS hUs hR hs hI P) hkg hwk hik hij hpj hrem hkeep
  rw [hbill, hej, hek] at he
  dsimp only [J] at he
  exact he.trans (by linarith only [hent, mul_le_mul_of_nonneg_left haxis (sub_nonneg.mpr P.lower)])

end JointEntropy.Low
