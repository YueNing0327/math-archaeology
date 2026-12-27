import JointEntropy.CompDefs
import JointEntropy.CompPhi
import JointEntropy.CompDelta
import JointEntropy.MidSheetIntegral

/-! Integrability of the compensation term on the actual transverse
sections. No positive lower bound for the section lengths is assumed. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Comp

theorem cost_integrable_area {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun x => cost (transverse U I x)) volume := by
  let A := transverse U I
  let l (x : ℝ) := volume.real (A x)
  have hl : Measurable l := by
    unfold l A
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  have hd : Measurable (fun x => delta (A x)) :=
    measurable_const.mul (transverse_height_data_at (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)
      hU hS hUs ⟨R, hR⟩ hs hI).1
  have hm : Measurable (fun x => cost (A x)) :=
    hl.mul (phi_continuous.measurable.comp (hd.div hl))
  have hsupport : support (fun x => cost (A x)) ⊆ Ioo 0 R := by
    intro x hx
    by_contra h
    have hzero : A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
    exact hx (by simp [hzero, cost, refund])
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    phi_continuous.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset hsupport).mp
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards with x
  have hA : MeasurableSet (A x) := hU.inter (measurable_prodMk_right hI)
  have hf : volume (A x) ≠ ⊤ := measure_ne_top_of_subset
    (show A x ⊆ Ioo 0 S from fun _ hy => hUs hy.1) measure_Ioo_lt_top.ne
  have hv := delta_valid hA hf
  have h01 : l x ∈ Icc (0:ℝ) 1 := by
    unfold l A
    rw [transverse_length hI]
    exact occ_mem_all (fun y t => rowIndicator_mem (I y) t) x
  have hr : delta (A x) / l x ∈ Icc (0:ℝ) (Real.log 2) := by
    rcases h01.1.eq_or_lt with h | h
    · simp only [← h, div_zero]
      exact ⟨le_rfl, Real.log_nonneg (by norm_num)⟩
    · exact ⟨div_nonneg hv.1 h.le, (div_le_iff₀ h).mpr hv.2⟩
  change ‖l x * phi (delta (A x) / l x)‖ ≤ C
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h01.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h01.2).trans (hC _ hr)

end JointEntropy.Comp
