import JointEntropy.HexOriginalData

/-!
# six-small.md §1 (2): payment by the original sheet

The row operator is evaluated on the original, uncompressed labels.
Only the ordinary occupancy entropy is spent on the Cb charge.
The entire transverse displacement remains as a separate integral.
-/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Hex

variable {U : Set ℝ} {I : ℝ → Set ℝ} {S R b : ℝ}

/-- For a finite row family we need no estimate on the logarithm
of an individual width. Empty rows cause no singular integral. -/
private theorem weighted_row [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hf : (range I).Finite) (w : Set ℝ → ℝ)
    (hm : Measurable (fun y => volume.real (I y) * w (I y))) :
    Integrable (fun y => volume.real (I y) * w (I y)) (volume.restrict U) := by
  obtain ⟨K,hK⟩ := (hf.image (fun A => volume.real A * w A)).isCompact.isBounded.exists_norm_le
  exact Integrable.of_bound hm.aestronglyMeasurable K
    (.of_forall fun y => hK _ ⟨I y,mem_range_self y,rfl⟩)

private theorem price_drop {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    price (u-t) ≤ 1+u+positivePrice 2.0472 u-t := by
  have h := positivePrice_mono (by norm_num : (1:ℝ) ≤ 2.0472) (sub_le_self u ht)
  unfold price
  linarith only [h,sixNegative_nonneg (-(u-t))]

theorem original_le
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) (he : Grid.Six.badWidth U I = b) :
    let v := fun y => height 0.157 (I y)
    (∫ y in U, 1-volume.real (I y)*(1+verticalCost (I y)+
      positivePrice 2.0472 (verticalCost (I y)))+Cb b*v y) +
    (∫ x, feeAt 0.157 (transverse U I x)) ≤ 1-areaPrice U I := by
  intro v
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  let l := fun y => volume.real (I y)
  let w := fun A => 1+verticalCost A+positivePrice 2.0472 (verticalCost A)
  obtain ⟨hm,hv,hover⟩ := original_row_data hR hs hI he
  obtain ⟨hT,ht,het⟩ := original_cross_data hU hS hUs hs hI
  have hl : Measurable l :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hcost : Measurable (fun y => verticalCost (I y)) := by
    simp_rw [verticalCost_eq]
    exact ((measurable_const.mul hm).div hl).sub hl.log
  have hwm : Measurable (fun y => w (I y)) :=
    (measurable_const.add hcost).add
      ((positivePrice_continuous (by norm_num : (1:ℝ) ≤ 2.0472)).measurable.comp hcost)
  have hwi := weighted_row (U := U) hf w (hl.mul hwm)
  obtain ⟨hW,heW⟩ := lift_by_rows hI hs hwm hwi
  have hc := (lift_by_rows hI hs hcost
    (weighted_row (U := U) hf verticalCost (hl.mul hcost))).1
  have hone : Integrable (fun _ => (1:ℝ)) (sheet U I) :=
    (lift_by_rows (w := fun _ => 1) hI hs measurable_const
      (weighted_row (U := U) hf (fun _ => 1) (hl.mul measurable_const))).1
  have hp : Integrable (fun z => price (verticalCost (I z.1)-crossCost U I z)) (sheet U I) := by
    have h := hc.sub ht
    refine (hone.add (h.abs.const_mul 3)).mono'
      (price_continuous.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_price_le _
  have hbound : areaPrice U I ≤
      (∫ y in U, l y*w (I y))-(∫ z, crossCost U I z ∂sheet U I) := by
    unfold l
    rw [← heW, ← integral_sub hW ht]
    exact integral_mono hp (hW.sub ht) fun z => price_drop (hT z) _
  rw [het] at hbound
  change (∫ y in U, 1-l y*w (I y)+Cb b*v y) + _ ≤ _
  have hh : Integrable (fun y => 1-l y*w (I y)) (volume.restrict U) :=
    (integrable_const _).sub hwi
  have hlw : Integrable (fun y => l y*w (I y)) (volume.restrict U) := hwi
  have hv' : Integrable v (volume.restrict U) := hv
  rw [integral_add hh (hv'.const_mul (Cb b)), integral_sub (integrable_const _) hlw,
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change Cb b * (∫ y in U, v y) ≤ entropy volume (occ (volume.restrict U) (rows I)) at hover
  linarith only [hover, hbound]

end JointEntropy.Hex

