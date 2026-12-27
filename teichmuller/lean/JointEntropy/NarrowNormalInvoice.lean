import JointEntropy.NarrowNormalLimit
import JointEntropy.GridInvoiceSplit

/-! The bounded, length-weighted invoice controls the integral of the
unweighted tariff *on the occupied set*. This argument uses the original
height 1/6 throughout and applies to all admissible tariffs. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Narrow
open JointEntropy.Low (Tariff)

variable {d : ℕ}

private def axisLine (k : Fin (d+1)) (y : Pt d) (t : ℝ) : Pt (d+1) :=
  k.insertNth t y

private theorem axisLine_measurable (k : Fin (d+1)) :
    Measurable (uncurry (fun t : ℝ => fun y : Pt d => axisLine k y t)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm.measurable

private theorem axis_fiber (S : Set (Pt (d+1))) (k : Fin (d+1)) (y : Pt d) (t : ℝ) :
    fiber S k (axisLine k y t) = {s | axisLine k y s ∈ S} := by
  simp only [fiber, axisLine, Fin.update_insertNth]

private theorem axis_lift {S : Set (Pt (d+1))} (hS : MeasurableSet S)
    (hs : S ⊆ unit (d+1)) (P : Tariff) (k : Fin (d+1)) (y : Pt d) :
    let F := S.indicator (fun x => unitCost P (fiber S k x))
    let A := {s | axisLine k y s ∈ S}
    IntegrableOn (fun t => F (axisLine k y t)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, F (axisLine k y t)) = volume.real A * unitCost P A ∧
    (∫ t in Ioo (0:ℝ) 1, ‖F (axisLine k y t)‖) = |volume.real A * unitCost P A| := by
  intro F A
  have ha : MeasurableSet A :=
    ((axisLine_measurable k).comp measurable_prodMk_right) hS
  have hsub : A ⊆ Ioo (0:ℝ) 1 := by
    intro s ht
    simpa only [axisLine, Fin.insertNth_apply_same] using hs ht k (mem_univ _)
  have he : (fun t => F (axisLine k y t)) = A.indicator (fun _ => unitCost P A) := by
    funext t
    simp only [F, A, indicator_apply, axis_fiber, mem_ofPred_eq]
  have hi : IntegrableOn (fun _ => unitCost P A) A :=
    integrableOn_const (measure_ne_top_of_subset hsub measure_Ioo_lt_top.ne)
  constructor
  · rw [he]
    exact ((integrable_indicator_iff ha).mpr hi).integrableOn
  constructor
  · rw [he, integral_indicator ha, Measure.restrict_restrict ha,
      inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul]
  · change (∫ t in Ioo (0:ℝ) 1, ‖(fun s => F (axisLine k y s)) t‖) = _
    rw [he]
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator ha, Measure.restrict_restrict ha, inter_eq_self_of_subset_left hsub,
      setIntegral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg measureReal_nonneg]

/-- Integrate the true per-unit cost over the occupied set. Integrability
comes from the section price bound, not from a bound on the logarithm. -/
theorem invoice_eq {d : ℕ} (P : Tariff)
    {S : Set (Pt d)} (hS : MeasurableSet S) (hs : S ⊆ unit d) (k : Fin d) :
    IntegrableOn (fun x => unitCost P (fiber S k x)) S ∧
    invoice P S k = ∫ x in S, unitCost P (fiber S k x) := by
  cases d with
  | zero => exact k.elim0
  | succ d =>
    let u := fun x => unitCost P (fiber S k x)
    let F := S.indicator u
    have hfinite (m : ℕ) : IsFiniteMeasure ((volume : Measure (Pt m)).restrict (unit m)) :=
      ⟨by rw [Measure.restrict_apply_univ, unit_volume]; exact ENNReal.one_lt_top⟩
    have hF : IntegrableOn F (unit (d+1)) := by
      rw [unit_integrable_iff k F]
      have hm : Measurable (fun z : ℝ × Pt d => F (k.insertNth z.1 z.2)) :=
        ((unitCost_measurable P hS hs k).indicator hS).comp (axisLine_measurable k)
      refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact .of_forall fun y => (axis_lift hS hs P k y).1
      have := hfinite d
      refine Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_left.aestronglyMeasurable 2 ?_
      filter_upwards with y
      change ‖∫ t in Ioo (0:ℝ) 1, ‖F (axisLine k y t)‖‖ ≤ 2
      have hb := charge_bound P (invoice_fiber_sub hs k (axisLine k y 0))
      rw [axis_fiber] at hb
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        show (∫ t in Ioo (0:ℝ) 1, ‖F (axisLine k y t)‖) = _ from
          (axis_lift hS hs P k y).2.2]
      exact hb
    have hu : IntegrableOn u S := by
      have := (integrable_indicator_iff hS).mp hF
      unfold IntegrableOn at this
      rwa [Measure.restrict_restrict hS, inter_eq_self_of_subset_left hs] at this
    have hp : IntegrableOn (fun x => volume.real (fiber S k x) *
        unitCost P (fiber S k x)) (unit (d+1)) := by
      have := hfinite (d+1)
      refine Integrable.of_bound ((invoice_length_measurable hS k).mul
        (unitCost_measurable P hS hs k)).aestronglyMeasurable 2 ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact charge_bound P (invoice_fiber_sub hs k x)
    refine ⟨hu, ?_⟩
    have he : (∫ x in unit (d+1), F x) = ∫ x in S, u x := by
      unfold F
      rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_self_of_subset_left hs]
    change invoice P S k = ∫ x in S, u x
    rw [← he, unit_split_integrable hF k, invoice, unit_split_integrable hp k]
    apply integral_congr_ae
    filter_upwards with y
    change (∫ t in Ioo (0:ℝ) 1, volume.real (fiber S k (axisLine k y t)) *
        unitCost P (fiber S k (axisLine k y t))) =
      ∫ t in Ioo (0:ℝ) 1, F (axisLine k y t)
    simp only [axis_fiber, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one, one_smul]
    exact (axis_lift hS hs P k y).2.1.symm

end JointEntropy.Grid.Narrow
