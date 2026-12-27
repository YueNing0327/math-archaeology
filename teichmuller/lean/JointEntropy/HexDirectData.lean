import JointEntropy.HexSmallDefs
import JointEntropy.HexMissing

/-! Finite row range also gives finite transverse range. In particular
the logarithmic prices in this proof are integrable without any uniform
lower bound on the length of nonempty sections. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex
variable {U : Set ℝ} {I : ℝ → Set ℝ} {w : ℝ → ℝ} {R : ℝ}

theorem label_measurable (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) (G : Set ℝ → ℝ) : Measurable (fun y => G (I y)) := by
  intro B _
  have he : (fun y => G (I y)) ⁻¹' B = ⋃ j ∈ range I ∩ G ⁻¹' B, {y | I y = j} := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hy => ⟨I y, ⟨mem_range_self _, hy⟩, rfl⟩, by rintro ⟨_,⟨_,hy⟩,rfl⟩; exact hy⟩
  rw [he]
  exact (hf.subset inter_subset_left).measurableSet_biUnion
    fun j _ => Comp.finite_row_fiber hI hf j

theorem transverse_range (U : Set ℝ) (hf : (range I).Finite) :
    (range (transverse U I)).Finite := by
  classical
  let := hf.fintype
  let F (S : Set (range I)) := {y | y ∈ U ∧ (⟨I y, mem_range_self y⟩ : range I) ∈ S}
  refine (finite_range F).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨{j | x ∈ j.val}, rfl⟩

theorem first_graph (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) : MeasurableSet {z : ℝ × ℝ | z.2 ∈ firstRowsAt 0.157 I z.1} := by
  have hm := label_measurable hI hf (firstHeightAt 0.157)
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))

theorem first_range (hf : (range I).Finite) : (range (firstRowsAt 0.157 I)).Finite := by
  refine (hf.image (fun A => Ioo 0 (firstHeightAt 0.157 A))).subset ?_
  rintro _ ⟨y,rfl⟩
  exact ⟨I y, mem_range_self _, rfl⟩

theorem first_sub (hs : ∀ y, I y ⊆ Ioo 0 R) (y : ℝ) :
    firstRowsAt 0.157 I y ⊆ Ioo 0 R := by
  by_cases hl : 0 ≤ R
  · apply Ioo_subset_Ioo_right
    refine (sub_le_self _ (height_bounds (I y)).1).trans ?_
    exact (measureReal_mono (hs y) measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo_of_le hl, sub_zero])
  have he : I y = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    hl (le_of_lt (lt_trans (hs y h).1 (hs y h).2))
  intro t ht
  have hf : firstHeightAt 0.157 (I y) ≤ 0 := (sub_le_self _ (height_bounds (I y)).1).trans_eq
    (by rw [he, measureReal_empty])
  exact (not_lt.mpr hf (lt_trans ht.1 ht.2)).elim

theorem label_integrable [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hw : Measurable w) (hfw : (range w).Finite) :
    Integrable (fun z => price (w z.1 - crossCost U I z)) (sheet U I) := by
  have hfin : IsFiniteMeasure (sheet U I) := by
    constructor
    rw [sheet, Measure.restrict_apply_univ]
    refine (measure_mono (show {z : ℝ × ℝ | z.2 ∈ I z.1} ⊆ univ ×ˢ Ioo 0 R from
      fun z hz => ⟨mem_univ _, hs z.1 hz⟩)).trans_lt ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_Ioo_lt_top
  have hc := transverse_range U hf
  have hC := label_measurable (I := transverse U I) ((measurable_snd hU).inter
    (measurable_swap hI)) hc verticalCost
  have hj := (hfw.prod (hc.image verticalCost)).isCompact
  obtain ⟨K, hK⟩ := hj.exists_bound_of_continuousOn
    (price_continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
  refine Integrable.of_bound (price_continuous.measurable.comp
    ((hw.comp measurable_fst).sub (hC.comp measurable_snd))).aestronglyMeasurable K ?_
  filter_upwards with z
  exact hK (w z.1, crossCost U I z)
    ⟨mem_range_self _, ⟨_, mem_range_self z.2, rfl⟩⟩

private theorem tag_eq_log (A : Set ℝ) :
    Pairing.tag (volume.real A) (feeAt 0.157 A) = Real.log (correctedLengthAt 0.157 A) := by
  have h := verticalCost_eq A
  unfold verticalCost at h
  unfold Pairing.tag Comp.tag feeAt
  linarith only [h]

/-- Fubini for the paired bill at a frozen label. This identity also
covers columns with zero measure, without a logarithm bound there. -/
theorem paired_area
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hF : Integrable (fun z => price (w z.1 - crossCost U I z)) (sheet U I)) :
    let g := fun x => Pairing.total chargePlan price w (transverse U I x)
    Integrable g volume ∧ (∫ x, g x) =
      ∫ z, price (w z.1 - crossCost U I z) ∂sheet U I := by
  classical
  intro g
  let F := fun z : ℝ × ℝ => price (w z.1 - crossCost U I z)
  let E := {z : ℝ × ℝ | z.2 ∈ I z.1}
  have hi : Integrable (E.indicator F) ((volume.restrict U).prod volume) :=
    (integrable_indicator_iff hI).mpr hF
  have hslice (x : ℝ) : (∫ y in U, E.indicator F (y,x)) = g x := by
    let B := {y | x ∈ I y}
    have hB : MeasurableSet B := measurable_prodMk_right hI
    have he : (fun y => E.indicator F (y,x)) = B.indicator (fun y => F (y,x)) := by
      funext y
      simp only [E, B, indicator_apply, mem_ofPred_eq]
    rw [he, integral_indicator hB, Measure.restrict_restrict hB, inter_comm]
    unfold g Pairing.total Pairing.bill Pairing.curve
    rw [show chargePlan.d = 0.157 by rfl, tag_eq_log]
    have hset : U ∩ B = transverse U I x := rfl
    rw [hset]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, crossCost, verticalCost, sub_neg_eq_add, add_comm]
  constructor
  · rw [← funext hslice]
    exact hi.integral_prod_right
  · change (∫ x, g x) = ∫ z in E, F z ∂((volume.restrict U).prod volume)
    rw [← integral_indicator hI, integral_prod_symm _ hi, funext hslice]

end JointEntropy.Hex
