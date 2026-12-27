import JointEntropy.CompDefs
import JointEntropy.CompDelta

/-! Fubini identifies areas and the actual mass moved by compression.
Only the measure of the row base is normalized; the vertical coordinates
themselves are not reordered. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Comp

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ}
  [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

/-- Both orders of integration for a bounded row family over the unit base.
The same argument applies to the original, compressed and removed sets. -/
theorem transverse_mass (hU : MeasurableSet U)
    (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun y => volume.real (I y)) (volume.restrict U) ∧
    Integrable (fun x => volume.real (transverse U I x)) volume ∧
    (∫ x, volume.real (transverse U I x)) = ∫ y in U, volume.real (I y) := by
  classical
  let G := {z : ℝ × ℝ | z.1 ∈ U ∧ z.2 ∈ I z.1}
  have hG : MeasurableSet G := (measurable_fst hU).inter hI
  have hsub : G ⊆ U ×ˢ Ioo 0 R := fun z hz => ⟨hz.1, hs z.1 hz.2⟩
  have hfin : volume U ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ, measure_univ]
    exact ENNReal.one_ne_top
  have hi : Integrable (rowIndicator G) (volume.prod volume) := by
    refine rowIndicator_integrable hG (measure_ne_top_of_subset hsub ?_)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hfin measure_Ioo_lt_top.ne
  have hrow (y : ℝ) :
      (∫ x, rowIndicator G (y,x)) = U.indicator (fun y => volume.real (I y)) y := by
    by_cases hy : y ∈ U
    · have hm : MeasurableSet (I y) := measurable_prodMk_left hI
      have he : (fun x => rowIndicator G (y,x)) = rowIndicator (I y) := by
        funext x
        simp only [G, rowIndicator, indicator_apply, mem_ofPred_eq, hy, true_and]
      rw [he, indicator_of_mem hy, rowIndicator, integral_indicator hm,
        setIntegral_const, smul_eq_mul, mul_one]
    · simp [G, rowIndicator, hy]
  have hcol (x : ℝ) :
      volume.real (transverse U I x) = ∫ y, rowIndicator G (y,x) := by
    have hm : MeasurableSet (transverse U I x) := measurable_prodMk_right hG
    have he : (fun y => rowIndicator G (y,x)) = rowIndicator (transverse U I x) := by
      funext y
      simp only [G, transverse, rowIndicator, indicator_apply, mem_ofPred_eq]
    rw [he, rowIndicator, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hr := hi.integral_prod_left
  simp_rw [hrow] at hr
  refine ⟨(integrable_indicator_iff hU).mp hr, ?_⟩
  simp_rw [hcol]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi, ← integral_indicator hU]
  exact integral_congr_ae (.of_forall hrow)

/-- Compression preserves the area, and its one-sided removed area is at
most (2 log 2 / 0.173) times the actual second-layer volume. -/
theorem motion (hU : MeasurableSet U) (hR : 0 ≤ R)
    (hs : ∀ y, I y ⊆ Ioo 0 R) (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    let A := transverse U I
    let B := transverse U (bottomRows I)
    Integrable (fun x => volume.real (A x)) volume ∧
    Integrable (fun x => volume.real (B x)) volume ∧
    Integrable (fun x => volume.real (A x \ B x)) volume ∧
    (∫ x, volume.real (A x)) = (∫ x, volume.real (B x)) ∧
    (∫ x, volume.real (A x \ B x)) ≤
      2*Real.log 2/0.173 * (∫ y in U, height 0.173 (I y)) := by
  intro A B
  obtain ⟨_, hA, h₁⟩ := transverse_mass hU hs hI
  obtain ⟨_, hB, h₂⟩ := transverse_mass hU (bottom_bounded hR hs) (bottom_graph hI)
  let J := fun y => I y \ bottomRows I y
  have hJ : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J z.1} := hI.diff (bottom_graph hI)
  have hsub : ∀ y, J y ⊆ Ioo 0 R := fun y => sdiff_subset.trans (hs y)
  obtain ⟨hi, hj, h₃⟩ := transverse_mass hU hsub hJ
  have he (x : ℝ) : A x \ B x = transverse U J x := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.1.2, fun hy => h.2 ⟨h.1.1, hy⟩⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, fun hy => h.2.2 hy.2⟩⟩
  simp_rw [he]
  refine ⟨hA, hB, hj, ?_, ?_⟩
  · simp_rw [bottom_length] at h₂
    exact h₁.trans h₂.symm
  · obtain ⟨_, _, _, hv, _⟩ := mid_row_geometry (δ := volume.restrict U) hR hs hI
    rw [h₃, ← integral_const_mul]
    exact integral_mono hi (hv.const_mul _) fun y =>
      moved (measurable_prodMk_left hI) (measure_ne_top_of_subset (hs y) measure_Ioo_lt_top.ne)

end JointEntropy.Comp

