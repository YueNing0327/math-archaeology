import JointEntropy.TransferDilate

/-! Exact change of scale for the physical area invoice.
Both restrictions in the sheet measure are transported by the same
measurable equivalence. No measurability of the row family is needed
for this identity, and no ratio is cancelled at a zero length. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid

theorem area_vanish {U : Set ℝ} (h : volume U = 0) (r : ℝ) (I : ℝ → Set ℝ) :
    area r U I = 0 := by
  simp [area, sheet, Measure.restrict_eq_zero.mpr h]

theorem resize_transverse (a : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) (x : ℝ) :
    transverse (dilation a U) (resize a I) x = dilation a (transverse U I (x/a)) := rfl

theorem resize_integral {a : ℝ} (ha : 0 < a) (U : Set ℝ) (I : ℝ → Set ℝ) (F : ℝ × ℝ → ℝ) :
    (∫ z, F (z.1/a,z.2/a) ∂sheet (dilation a U) (resize a I)) =
      a^2 * ∫ z, F z ∂sheet U I := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha.ne'))).toMeasurableEquiv
  have e_apply (z : ℝ × ℝ) : e z = (z.1 / a,z.2 / a) := by
    change a⁻¹ • z = _
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hmap : Measure.map e μ = ENNReal.ofReal (a^2) • μ := by
    change Measure.map (fun z => a⁻¹ • z) μ = _
    rw [Measure.map_addHaar_smul μ (inv_ne_zero ha.ne'), Module.finrank_prod,
      Module.finrank_self, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _)]
  have hd : dilation a U ×ˢ (univ : Set ℝ) = e ⁻¹' (U ×ˢ (univ : Set ℝ)) := by
    ext z
    simp only [mem_prod, mem_preimage, mem_univ, and_true, e_apply]
    rfl
  have hs : {z : ℝ × ℝ | z.2 ∈ resize a I z.1} = e ⁻¹' {z : ℝ × ℝ | z.2 ∈ I z.1} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, e_apply]
    rfl
  have he : Measure.map e (sheet (dilation a U) (resize a I)) =
      ENNReal.ofReal (a^2) • sheet U I := by
    unfold sheet
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
      hd, hs, ← e.restrict_map, ← e.restrict_map, hmap, Measure.restrict_smul, Measure.restrict_smul]
  simp_rw [← e_apply]
  rw [← integral_map_equiv e F, he, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

theorem area_resize {a : ℝ} (ha : 0 < a) (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :
    area r (dilation a U) (resize a I) = a^2 * area r U I := by
  unfold area
  rw [← resize_integral ha]
  apply integral_congr_ae
  filter_upwards with z
  rw [resize_transverse, resize, dilate_length ha, dilate_length ha, mul_div_mul_left _ _ ha.ne']

end JointEntropy.Grid

