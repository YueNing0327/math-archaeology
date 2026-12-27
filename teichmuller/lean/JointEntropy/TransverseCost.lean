import JointEntropy.FirstHeight
import JointEntropy.RowData

/-! Absolute integrability and horizontal integration on the actual sheet.
The base restriction is on the first coordinate (the row variable). -/

noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

def sheet (D : Set ℝ) (I : ℝ → Set ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict D).prod volume).restrict {z : ℝ × ℝ | z.2 ∈ I z.1}

def crossCost (D : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) : ℝ :=
  -Real.log (correctedLength (transverse D I z.2))

variable {D : Set ℝ} {I : ℝ → Set ℝ} {R S : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict D)]

theorem cross_data (hD : MeasurableSet D) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∀ z, 0 ≤ crossCost D I z) ∧ Integrable (crossCost D I) (sheet D I) ∧
    (∫ z, crossCost D I z ∂sheet D I) = correctedEntropy D I := by
  classical
  let A := transverse D I
  let β := fun x => volume.real (A x)
  let C := fun x => -Real.log (correctedLength (A x))
  let B := fun x => {y | x ∈ I y}
  let F := {z : ℝ × ℝ | z.2 ∈ I z.1}.indicator (crossCost D I)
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
  obtain ⟨hm, hv⟩ := transverse_height_data hD hS hDs ⟨R, hR⟩ hs hI
  have hA : MeasurableSet {z : ℝ × ℝ | z.2 ∈ A z.1} :=
    (measurable_snd hD).inter (measurable_swap hI)
  have hheight := (row_geometry (δ := volume.restrict D) (I := A) hS
    (fun _ _ h => hDs h.1) hA).2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro z
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    · refine (mul_le_of_le_one_right (h01 z.2).1 (Real.exp_le_one_iff.mpr ?_)).trans (h01 z.2).2
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
        (by exact mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
        (hheight z.2).1)) (h01 z.2).1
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
    simp_rw [corrected_section]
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

end JointEntropy
