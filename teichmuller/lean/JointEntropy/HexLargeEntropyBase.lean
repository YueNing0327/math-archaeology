import JointEntropy.HexAllocation
import JointEntropy.HexOriginalData

/-! On a bounded sheet the ordinary entropy of columns, computed inside
the physical window, is dominated by the actual corrected entropy. -/
open MeasureTheory Set
namespace JointEntropy.Hex

theorem bounded_entropy {U : Set ℝ} {I : ℝ → Set ℝ} {S R : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    entropy (volume.restrict (Ioo 0 R)) (occ (volume.restrict U) (rows I)) ≤
      correctedEntropyAt 0.157 U I := by
  classical
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  rw [← entropy_restrict (μ := volume) hsupp]
  obtain ⟨_, hi, h⟩ := original_cross_data (R := (⟨R,hR⟩ : Ici (0:ℝ)).val) hU hS hUs hs hI
  have hp : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine (le_add_of_nonneg_right (integral_nonneg (fun x =>
    mul_nonneg hp (height_bounds (transverse U I x)).1))).trans (h.ge.trans_eq ?_)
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

end JointEntropy.Hex
