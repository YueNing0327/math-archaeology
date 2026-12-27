import JointEntropy.FaceDefs

/-! Convert the two actual faces of each box direction to the normalized
face averages. Finiteness is shown before using toReal on any perimeter. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {l u : Point n} {a : Table n} {p : ℝ}

/-- Arbitrary translates remain bounded in all directional variations. -/
theorem boxRegion_finiteMoment (h : ∀ i, l i < u i) :
    (boxRegion l u h).FiniteMoment := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := l) (b := u)).isBounded.exists_norm_le
  refine Region.finiteMoment_of_bound (R := R) fun i => ?_
  rw [boxRegion_totalVariation, ae_add_measure_iff]
  have hface {t : ℝ} (ht : t ∈ Icc (l i) (u i)) : ∀ᵐ x ∂boxFace l u i t, ‖x‖ ≤ R :=
    (boxFace_ae_mem_Icc i ht).mono fun x hx => hR x hx
  exact ⟨hface ⟨le_rfl, (h i).le⟩, hface ⟨(h i).le, le_rfl⟩⟩

theorem boxFace_continuous_integrable {f : Point n → ℝ} (hf : Continuous f)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (l i) (u i)) :
    Integrable f (boxFace l u i t) := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((boxFace_ae_mem_Icc i ht).mono fun x hx => hc x hx)

theorem boxFace_weight_integrable (hp : 1 ≤ p) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (l i) (u i)) :
    Integrable (weight a p i) (boxFace l u i t) :=
  boxFace_continuous_integrable (weight_continuous a hp i) i ht

theorem boxSet_real_pos (h : ∀ i, l i < u i) :
    0 < volume.real (boxSet l u) :=
  ENNReal.toReal_pos (boxRegion l u h).positive.ne' (boxRegion l u h).finite.ne

theorem boxFace_real_pos (h : ∀ i, l i < u i) (i : Fin n) (t : ℝ) :
    0 < (boxFace l u i t).real univ := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [boxFace_univ]
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (h j))

theorem boxFace_real_mul_side (h : ∀ i, l i < u i) (i : Fin n) (t : ℝ) :
    (boxFace l u i t).real univ * (u i - l i) = volume.real (boxSet l u) := by
  rw [measureReal_def, measureReal_def, boxFace_univ, boxSet_volume,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h i).le)]

theorem boxFace_integral_avg (h : ∀ i, l i < u i) (i : Fin n) (t : ℝ) (f : Point n → ℝ) :
    (∫ x, f x ∂boxFace l u i t) =
      faceAvg l u i t f * volume.real (boxSet l u) / (u i - l i) := by
  rw [← boxFace_real_mul_side h i t, faceAvg, ← mul_assoc, div_mul_cancel₀ _
    (boxFace_real_pos h i t).ne', mul_div_cancel_right₀ _ (sub_pos.mpr (h i)).ne']

/-- One unnormalized directional charge, available also without sign
conditions on the table since this equality is purely real-valued. -/
theorem boxRegion_rowCharge (h : ∀ i, l i < u i) (hp : 1 ≤ p) (i : Fin n) :
    (∫ x, weight a p i x ∂((boxRegion l u h).derivative i).totalVariation) =
      rowCharge a p l u i * volume.real (boxSet l u) := by
  rw [boxRegion_totalVariation, integral_add_measure
    (boxFace_weight_integrable hp i ⟨le_rfl, (h i).le⟩)
    (boxFace_weight_integrable hp i ⟨(h i).le, le_rfl⟩),
    boxFace_integral_avg h i (l i), boxFace_integral_avg h i (u i), rowCharge]
  ring

/-- Useful for combining boxes whose touching faces cancel. -/
theorem perimeter_toReal_of_finiteMoment {E : Region n} (ha : 0 ≤ a)
    (hp : 1 ≤ p) (hE : E.FiniteMoment) :
    (perimeter a p E).toReal =
      ∑ i, ∫ x, weight a p i x ∂(E.derivative i).totalVariation := by
  rw [perimeter, ENNReal.toReal_sum (fun i _ =>
    (hE.weight_integrable ha hp i).lintegral_lt_top.ne)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall (weight_nonneg ha p i))
    (hE.weight_integrable ha hp i).aestronglyMeasurable).symm

theorem boxRegion_perimeter_toReal (ha : 0 ≤ a) (hp : 1 ≤ p) (h : ∀ i, l i < u i) :
    (perimeter a p (boxRegion l u h)).toReal =
      (∑ i, rowCharge a p l u i) * volume.real (boxSet l u) := by
  rw [perimeter_toReal_of_finiteMoment ha hp (boxRegion_finiteMoment h), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => boxRegion_rowCharge h hp i

theorem box_cost_toReal (ha : 0 ≤ a) (hp : 1 ≤ p) (h : ∀ i, l i < u i) :
    (cost a p (boxRegion l u h)).toReal = ∑ i, rowCharge a p l u i := by
  rw [cost, ENNReal.toReal_div, boxRegion_perimeter_toReal ha hp h, boxRegion_carrier,
    ← measureReal_def, mul_div_cancel_right₀ _ (boxSet_real_pos h).ne']

/-- Cost remains in ℝ≥0∞. In particular this formula cannot collapse an
infinite perimeter to zero. Neither centering nor strict positivity is required. -/
theorem box_cost (ha : 0 ≤ a) (hp : 1 ≤ p) (h : ∀ i, l i < u i) :
    cost a p (boxRegion l u h) = ENNReal.ofReal (∑ i, rowCharge a p l u i) := by
  rw [← box_cost_toReal ha hp h, ENNReal.ofReal_toReal
    ((boxRegion_finiteMoment h).cost_lt_top ha hp).ne]

end Teichmuller

