import JointEntropy.TransverseCost

/-! Row integrals on an occupied sheet. Logarithmic prices may be
unbounded on short rows: only the length-weighted price must be integrable. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ}


theorem lift_by_rows {w : ℝ → ℝ}
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hs : ∀ y, I y ⊆ Ioo 0 R) (hm : Measurable w)
    (hi : Integrable (fun y => volume.real (I y) * w y) (volume.restrict D)) :
    Integrable (fun z => w z.1) (sheet D I) ∧
    (∫ z, w z.1 ∂sheet D I) = ∫ y in D, volume.real (I y) * w y := by
  classical
  let E := {z : ℝ × ℝ | z.2 ∈ I z.1}
  let f := E.indicator (fun z => w z.1)
  have hmI (y : ℝ) : MeasurableSet (I y) := measurable_prodMk_left hI
  have hf (y : ℝ) : (fun x => f (y,x)) = (I y).indicator (fun _ => w y) := by
    funext x
    simp only [f, E, indicator_apply, mem_ofPred_eq]
  have hfi : Integrable f ((volume.restrict D).prod volume) := by
    have hfmeas : Measurable f := (hm.comp measurable_fst).indicator hI
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with y
      rw [hf]
      exact (integrable_indicator_iff (hmI y)).mpr (integrableOn_const
        (measure_ne_top_of_subset (hs y) measure_Ioo_lt_top.ne))
    · refine hi.norm.congr ?_
      filter_upwards with y
      change ‖volume.real (I y) * w y‖ = ∫ x, ‖(fun t => f (y,t)) x‖
      rw [hf, norm_mul, Real.norm_eq_abs (volume.real _), abs_of_nonneg measureReal_nonneg]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hmI y), setIntegral_const, smul_eq_mul]
  refine ⟨(integrable_indicator_iff hI).mp hfi, ?_⟩
  unfold sheet
  rw [← integral_indicator hI, integral_prod f hfi]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ x, f (y,x)) = _
  rw [hf, integral_indicator (hmI y), setIntegral_const, smul_eq_mul]

def verticalCost (A : Set ℝ) := -Real.log (correctedLength A)

theorem verticalCost_eq (A : Set ℝ) :
    verticalCost A = 2 * Real.log 2 * height (1/6) A / volume.real A - Real.log (volume.real A) := by
  unfold verticalCost correctedLength
  by_cases hz : volume.real A = 0
  · simp [hz]
  rw [Real.log_mul hz (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem vertical_data [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun y => verticalCost (I y)) ∧
      Integrable (fun y => volume.real (I y) * verticalCost (I y)) (volume.restrict D) := by
  obtain ⟨hl, hm, hli, hv, _, _⟩ := row_geometry (δ := volume.restrict D) hR hs hI
  obtain ⟨hp, _, _⟩ := row_components (δ := volume.restrict D) hR hs hI (le_refl (1:ℝ))
  constructor
  · simp_rw [verticalCost_eq]
    exact ((measurable_const.mul hm).div hl).sub hl.log
  · unfold verticalCost
    simp_rw [corrected_section]
    have he (x : ℝ) : H x = 1 - x - psi x := by
      unfold H Real.negMulLog psi
      ring
    simp_rw [he]
    exact (((integrable_const (1:ℝ)).sub hli).sub hp).add (hv.const_mul _)

/-- A compressed row is an initial interval, so its displacement is zero. -/
theorem first_length {A : Set ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) :
    let B := Ioo 0 (firstHeight A)
    volume.real B = firstHeight A ∧ height (1/6) B = 0 ∧
      verticalCost B = -Real.log (firstHeight A) := by
  intro B
  have hh := (firstHeight_mem hR hs).1
  have hl : volume.real B = firstHeight A := by
    unfold B
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left hh]
  have hv : height (1/6) B = 0 := by
    unfold height B
    rw [displacement_div_eq_prefixHeight measurableSet_Ioo measure_Ioo_lt_top.ne
      (Real.log_pos (by norm_num))]
    exact prefixHeight_self (rate_bounds (d := 1/6) ⟨le_rfl, by norm_num⟩).1
      initialRow_mem ⟨firstHeight A, hh⟩ (rowIndicator_binary _)
  exact ⟨hl, hv, by rw [verticalCost_eq, hv, hl]; simp⟩

end JointEntropy

