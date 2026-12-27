import JointEntropy.Layer
import JointEntropy.Overlap

/-!
Disintegrate the original unit row measure into the two sets in joint.md.
When the good set is null, its scaled restriction is zero, not a
probability measure. The occupancy identity still holds in this case.
-/
noncomputable section
open MeasureTheory
namespace JointEntropy

variable {Y X : Type*} [MeasurableSpace Y]
  {δ : Measure Y} [IsProbabilityMeasure δ] {v : Y → ℝ} {f : Y → X → ℝ} {b : ℝ}

def badLaw (δ : Measure Y) (v : Y → ℝ) : Measure Y :=
  (δ {y | 0 < v y})⁻¹ • δ.restrict {y | 0 < v y}

def goodLaw (δ : Measure Y) (v : Y → ℝ) : Measure Y :=
  (δ {y | 0 < v y}ᶜ)⁻¹ • δ.restrict {y | 0 < v y}ᶜ

private theorem law_prob {S : Set Y} (hS : 0 < δ.real S) :
    IsProbabilityMeasure ((δ S)⁻¹ • δ.restrict S) := by
  have h : δ S ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hS.ne'
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- Undo conditional averaging. No nonzero-mass assumption: a null
class contributes the integral against the zero measure. -/
theorem undo_law (S : Set Y) (w : Y → ℝ) :
    δ.real S * (∫ y, w y ∂(δ S)⁻¹ • δ.restrict S) = ∫ y in S, w y ∂δ := by
  by_cases h : δ.real S = 0
  · have hz : δ S = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
    rw [h, zero_mul, Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
  · rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
      ← measureReal_def, mul_inv_cancel₀ h, one_mul]

theorem bad_data (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hb : 0 < b) (he : δ.real {y | 0 < v y} = b) :
    IsProbabilityMeasure (badLaw δ v) ∧ Integrable v (badLaw δ v) ∧
    (∫ y, v y ∂δ) = b * (∫ y, v y ∂badLaw δ v) ∧
    (∀ t : ℝ, 0 ≤ t → level δ v t = b * level (badLaw δ v) v t) := by
  have hp := hb.trans_eq he.symm
  have hne : δ {y | 0 < v y} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hp.ne'
  refine ⟨law_prob hp, (integrable_inv_smul_measure hne (measure_ne_top _ _)).mpr
    hv.restrict, ?_, ?_⟩
  · rw [← he, badLaw, undo_law]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      le_antisymm (not_lt.mp hy) (hv0 y)).symm
  · intro t ht
    have hsub : {y | t < v y} ⊆ {y | 0 < v y} := fun _ h => ht.trans_lt h
    have hs : MeasurableSet {y | t < v y} := measurableSet_lt measurable_const hm
    rw [level, level, badLaw, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      measureReal_restrict_apply hs, Set.inter_eq_self_of_subset_left hsub,
      ← measureReal_def, he, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

theorem good_data (hm : Measurable v) (hv0 : ∀ y, 0 ≤ v y)
    (hb : b < 1) (he : δ.real {y | 0 < v y} = b) :
    IsProbabilityMeasure (goodLaw δ v) ∧ ∀ᵐ z ∂goodLaw δ v, v z = 0 := by
  have hs : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
  refine ⟨law_prob ?_, Measure.ae_smul_measure ?_ _⟩
  · rw [probReal_compl_eq_one_sub hs, he]
    exact sub_pos.mpr hb
  · filter_upwards [ae_restrict_mem hs.compl] with z hz
    exact le_antisymm (not_lt.mp hz) (hv0 z)

theorem mixture (hm : Measurable v) (hf : ∀ x, Integrable (fun y => f y x) δ)
    (he : δ.real {y | 0 < v y} = b) (x : X) :
    occ δ f x = (1-b) * occ (goodLaw δ v) f x + b * occ (badLaw δ v) f x := by
  have hs : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
  unfold occ goodLaw badLaw
  rw [← he, ← probReal_compl_eq_one_sub hs, undo_law, undo_law, add_comm,
    integral_add_compl hs (hf x)]

/-- paths.md (8) with level lengths taken directly in the original law. -/
def rawT2 (b p : ℝ) (δ : Measure Y) (v : Y → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), level δ v t * heightFactor p (level δ v t / b)

theorem rawT2_eq (p : ℝ) (hm : Measurable v) (hv : Integrable v δ)
    (hv0 : ∀ y, 0 ≤ v y) (hb : 0 < b) (he : δ.real {y | 0 < v y} = b) :
    rawT2 b p δ v = T2 b p (badLaw δ v) v := by
  have hl := (bad_data hm hv hv0 hb he).2.2.2
  rw [T2_paths hb (fun t => b * level (badLaw δ v) v t) (fun _ => rfl)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hl t (Set.mem_Ioi.mp ht).le]

end JointEntropy
