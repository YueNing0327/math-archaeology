import JointEntropy.HexLargeDefs
import JointEntropy.HexOriginalData
import JointEntropy.HexDirectLabel

/-! six-large.md §1. Keep the full vertical price on the original
first-height interval. Only the transverse loss is multiplied by F. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex
variable {U : Set ℝ} {I : ℝ → Set ℝ} {R M : ℝ}

/-- No logarithm is inverted here. In particular retained 0 = 1. -/
theorem retained_eq (f : ℝ) : retained f = 1-f*price (-Real.log f) := by
  rw [retained, cutPsi, psi, price, neg_neg]
  ring

/-- The transverse integral is on the same occupied sheet as the price. -/
theorem cross_eq_corrected
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hi : Integrable (crossCost U I) (sheet U I)) :
    (∫ z, crossCost U I z ∂sheet U I) = correctedEntropyAt 0.157 U I := by
  classical
  let E := {z : ℝ × ℝ | z.2 ∈ I z.1}
  have hF : Integrable (E.indicator (crossCost U I)) ((volume.restrict U).prod volume) :=
    (integrable_indicator_iff hI).mpr hi
  rw [sheet, ← integral_indicator hI, integral_prod_symm _ hF, correctedEntropyAt]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let B := {y | x ∈ I y}
  have hB : MeasurableSet B := measurable_prodMk_right hI
  have he : (fun y => E.indicator (crossCost U I) (y,x)) =
      B.indicator (fun _ => verticalCost (transverse U I x)) := by
    funext y
    simp only [E, B, indicator_apply, mem_ofPred_eq, crossCost]
  dsimp only
  rw [he, integral_indicator hB, setIntegral_const, measureReal_restrict_apply hB, inter_comm,
    smul_eq_mul]
  rfl

theorem large_first_raw
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (_hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite) :
    1-areaPrice U (firstRowsAt 0.157 I) ≤
      (∫ y in U, retained (firstHeightAt 0.157 (I y))) +
      2.0472*correctedEntropyAt 0.157 U (firstRowsAt 0.157 I) := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hu : volume U ≠ ⊤ := by rw [hlen]; simp
  let J := firstRowsAt 0.157 I
  let f (y : ℝ) := firstHeightAt 0.157 (I y)
  let W (y : ℝ) := price (verticalCost (J y))
  have hj := first_graph hI hf
  have hjs := first_sub hs
  have hjf := first_range hf
  have hl (y : ℝ) : volume.real (J y) = f y := (first_length (I y)).1
  have hw (y : ℝ) : verticalCost (J y) = -Real.log (f y) := (first_length (I y)).2.2
  have hwm : Measurable W := label_measurable hj hjf (fun A => price (verticalCost A))
  have hwi : Integrable (fun y => volume.real (J y)*W y) (volume.restrict U) :=
    Pairing.finite_labels hu hj hjf (fun A => volume.real A*price (verticalCost A))
  obtain ⟨hW, heW⟩ := lift_by_rows (I := J) (w := W) hj hjs hwm hwi
  have hfw : (range (fun y => verticalCost (J y))).Finite := by
    refine (hjf.image verticalCost).subset ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨J y, mem_range_self _, rfl⟩
  have hp := label_integrable (I := J) (w := fun y => verticalCost (J y)) hU hjs hj hjf
    (label_measurable hj hjf verticalCost) hfw
  obtain ⟨hT,ht,_⟩ := original_cross_data (I := J) hU hS hUs hjs hj
  have hbound : (∫ y in U, volume.real (J y)*W y) -
      2.0472*correctedEntropyAt 0.157 U J ≤ areaPrice U J := by
    rw [← heW, ← cross_eq_corrected hj ht, ← integral_const_mul,
      ← integral_sub hW (ht.const_mul _)]
    refine integral_mono (hW.sub (ht.const_mul _)) hp fun z => ?_
    change price (verticalCost (J z.1)) - 2.0472*crossCost U J z ≤
      price (verticalCost (J z.1)-crossCost U J z)
    have h := price_slope_le (sub_le_self (verticalCost (J z.1)) (hT z))
    linarith only [h]
  have he (y : ℝ) : retained (f y) = 1-volume.real (J y)*W y := by
    unfold W
    rw [retained_eq, hl, hw]
  change 1-areaPrice U J ≤ (∫ y in U, retained (f y)) + 2.0472*correctedEntropyAt 0.157 U J
  simp_rw [he]
  rw [integral_sub (integrable_const _) hwi, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  linarith only [hbound]

end JointEntropy.Hex
