import JointEntropy.MidRowData
import JointEntropy.MidFirstTransverse
import JointEntropy.MidFirstHeight
import JointEntropy.SheetIntegral

/-! Transverse and vertical prices on the actual occupied sheet, with
the common physical prefix price d = 0.173. The measure and the operation
of lifting a row integral do not depend on d. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

alias mid_lift_by_rows := lift_by_rows

private theorem mid_price_mem : (0.173 : ℝ) ∈ Icc (1/6 : ℝ) 0.173 := by norm_num

def midCrossCost (D : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) : ℝ :=
  -Real.log (correctedLengthAt 0.173 (transverse D I z.2))

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

theorem mid_cross_data (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∀ z, 0 ≤ midCrossCost D I z) ∧ Integrable (midCrossCost D I) (sheet D I) ∧
    (∫ z, midCrossCost D I z ∂sheet D I) = correctedEntropyAt 0.173 D I := by
  classical
  let A := transverse D I
  let β := fun x => volume.real (A x)
  let C := fun x => -Real.log (correctedLengthAt 0.173 (A x))
  let B := fun x => {y | x ∈ I y}
  let F := {z : ℝ × ℝ | z.2 ∈ I z.1}.indicator (midCrossCost D I)
  have hB (x : ℝ) : MeasurableSet (B x) := measurable_prodMk_right hI
  have hlen (x : ℝ) : (volume.restrict D).real (B x) = β x := by
    rw [measureReal_restrict_apply (hB x), inter_comm]
    rfl
  have h01 (x : ℝ) : β x ∈ Icc (0:ℝ) 1 := by
    rw [← hlen]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hβ : Measurable β := by
    unfold β A
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  obtain ⟨hm, hv⟩ := transverse_height_data_at mid_price_mem hD hS hDs ⟨R, hR⟩ hs hI
  refine ⟨?_, ?_⟩
  · intro z
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    · refine (mul_le_of_le_one_right (h01 z.2).1 (Real.exp_le_one_iff.mpr ?_)).trans (h01 z.2).2
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
        (by exact mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
        (height_at_bounds mid_price_mem (A z.2)).1)) (h01 z.2).1
  have hC : Measurable C :=
    (hβ.mul (((measurable_const.mul hm).neg.div hβ).exp)).log.neg
  have hF : Measurable F := (hC.comp measurable_snd).indicator hI
  have hslice (x : ℝ) : (fun y => F (y,x)) = (B x).indicator (fun _ => C x) := by
    funext y
    simp only [F, B, indicator_apply, mem_ofPred_eq]
    rfl
  have he : Integrable (fun x => H (β x)) volume := by
    have hsup : support (fun x => H (β x)) ⊆ Ioo 0 R := by
      intro x hx
      by_contra h
      have hz : A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
      exact hx (by simp [β, hz])
    apply (integrableOn_iff_integrable_of_support_subset hsup).mp
    have hb : Integrable β (volume.restrict (Ioo 0 R)) := by
      refine Integrable.of_bound hβ.aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
      exact (h01 x).2
    exact integrable_entropy hb h01
  have hi : Integrable (fun x => β x * C x) volume := by
    dsimp only [β, C]
    simp_rw [corrected_section_at mid_price_mem]
    exact he.add (hv.const_mul _)
  have hiF : Integrable F ((volume.restrict D).prod volume) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      rw [hslice]
      exact (integrable_const _).indicator (hB x)
    · refine hi.norm.congr ?_
      filter_upwards with x
      change ‖β x * C x‖ = ∫ y in D, ‖(fun t => F (t,x)) y‖
      rw [hslice, norm_mul, Real.norm_eq_abs (β x), abs_of_nonneg (h01 x).1]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (hB x), setIntegral_const, smul_eq_mul, hlen]
  refine ⟨(integrable_indicator_iff hI).mp hiF, ?_⟩
  unfold sheet
  rw [← integral_indicator hI, integral_prod_symm F hiF]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y in D, F (y,x)) = β x * C x
  rw [hslice, integral_indicator (hB x), setIntegral_const, smul_eq_mul, hlen]

def midVerticalCost (A : Set ℝ) := -Real.log (correctedLengthAt 0.173 A)

theorem mid_verticalCost_eq (A : Set ℝ) :
    midVerticalCost A = 2 * Real.log 2 * height 0.173 A / volume.real A - Real.log (volume.real A) := by
  unfold midVerticalCost correctedLengthAt
  by_cases hz : volume.real A = 0
  · simp [hz]
  rw [Real.log_mul hz (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem mid_vertical_data
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun y => midVerticalCost (I y)) ∧
      Integrable (fun y => volume.real (I y) * midVerticalCost (I y)) (volume.restrict D) := by
  obtain ⟨hl, hm, hli, hv, _, _⟩ := mid_row_geometry (δ := volume.restrict D) hR hs hI
  obtain ⟨hp, _, _⟩ := mid_row_components (δ := volume.restrict D) hR hs hI (le_refl (1:ℝ))
  constructor
  · simp_rw [mid_verticalCost_eq]
    exact ((measurable_const.mul hm).div hl).sub hl.log
  · unfold midVerticalCost
    simp_rw [corrected_section_at mid_price_mem]
    have he (x : ℝ) : H x = 1 - x - psi x := by
      unfold H Real.negMulLog psi
      ring
    simp_rw [he]
    exact (((integrable_const (1:ℝ)).sub hli).sub hp).add (hv.const_mul _)

/-- A compressed row is an initial interval, so its displacement is zero. -/
theorem mid_first_length {A : Set ℝ} (hR : 0 ≤ R) (hs : A ⊆ Ioo 0 R) :
    let B := Ioo 0 (firstHeightAt 0.173 A)
    volume.real B = firstHeightAt 0.173 A ∧ height 0.173 B = 0 ∧
      midVerticalCost B = -Real.log (firstHeightAt 0.173 A) := by
  intro B
  have hh := (firstHeightAt_mem mid_price_mem hR hs).1
  have hl : volume.real B = firstHeightAt 0.173 A := by
    unfold B
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left hh]
  have hv : height 0.173 B = 0 := by
    unfold height B
    rw [displacement_div_eq_prefixHeight measurableSet_Ioo measure_Ioo_lt_top.ne
      (Real.log_pos (by norm_num))]
    exact prefixHeight_self (rate_bounds mid_price_mem).1
      initialRow_mem ⟨firstHeightAt 0.173 A, hh⟩ (rowIndicator_binary _)
  exact ⟨hl, hv, by rw [mid_verticalCost_eq, hv, hl]; simp⟩

end JointEntropy

