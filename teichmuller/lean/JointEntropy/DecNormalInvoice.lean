import JointEntropy.GridInvoice

/-! Normal-direction billing for any measurable tariff dominated by the
reference price, without dividing by the length of an empty section. -/

open MeasureTheory Set Function
namespace JointEntropy.Grid.Dec

theorem invoice_of_bound {d : ℕ} {B : ℝ → ℝ} {S : Set (Pt d)}
    (hS : MeasurableSet S) (hs : S ⊆ unit d) (k : Fin d)
    (hm : Measurable (fun x => unitCost B (fiber S k x)))
    (hdom : ∀ A : Set ℝ, A ⊆ Ioo 0 1 → |unitCost B A| ≤ 1.431 * unitCost (midB 9) A)
    (hbound : ∀ A : Set ℝ, A ⊆ Ioo 0 1 → |sectionPrice B A| ≤ 6) :
    IntegrableOn (fun x => unitCost B (fiber S k x)) S ∧
      invoice B S k = ∫ x in S, unitCost B (fiber S k x) := by
  have hi : IntegrableOn (fun x => unitCost B (fiber S k x)) S := by
    have h := (Grid.invoice_eq (by norm_num : (9 : ℝ) ≤ 9) hS hs k).1
    refine Integrable.mono' (Integrable.const_mul h 1.431) hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hdom _ (invoice_fiber_sub hs k x)
  refine ⟨hi, ?_⟩
  cases d with
  | zero => exact k.elim0
  | succ d =>
    let F := S.indicator (fun x => unitCost B (fiber S k x))
    have hF : IntegrableOn F (unit (d+1)) :=
      ((integrable_indicator_iff hS).mpr hi).integrableOn
    have hP : IntegrableOn (fun x => sectionPrice B (fiber S k x)) (unit (d+1)) := by
      have : IsFiniteMeasure ((volume : Measure (Pt (d+1))).restrict (unit (d+1))) :=
        ⟨by rw [Measure.restrict_apply_univ, unit_volume]; exact ENNReal.one_lt_top⟩
      refine Integrable.of_bound ((invoice_length_measurable hS k).mul hm).aestronglyMeasurable 6 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hbound _ (invoice_fiber_sub hs k x)
    have he : (∫ x in unit (d+1), F x) = ∫ x in S, unitCost B (fiber S k x) := by
      unfold F
      rw [integral_indicator hS,
        Measure.restrict_restrict hS, inter_eq_self_of_subset_left hs]
    rw [← he, unit_split_integrable hF k, invoice, unit_split_integrable hP k]
    apply integral_congr_ae
    filter_upwards with y
    let A : Set ℝ := {s | k.insertNth s y ∈ S}
    have hA : MeasurableSet A :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm.measurable.comp
        (measurable_prodMk_right (y := y))) hS
    have hsub : A ⊆ Ioo (0:ℝ) 1 := by
      intro s h
      simpa only [Fin.insertNth_apply_same] using hs h k (mem_univ _)
    have hfiber (s : ℝ) : fiber S k (k.insertNth s y) = A := by
      simp only [A, fiber, Fin.update_insertNth]
    have hline : (fun s : ℝ => F (k.insertNth s y)) = A.indicator (fun _ => unitCost B A) := by
      funext s
      unfold F
      by_cases h : k.insertNth s y ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (show s ∈ A from h), hfiber]
      · rw [indicator_of_notMem h, indicator_of_notMem (show s ∉ A from h)]
    simp only [hfiber, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one, one_smul]
    rw [hline, integral_indicator hA, Measure.restrict_restrict hA, inter_eq_self_of_subset_left hsub,
      setIntegral_const, smul_eq_mul]
    rfl

end JointEntropy.Grid.Dec
