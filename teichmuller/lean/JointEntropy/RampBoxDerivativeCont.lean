import JointEntropy.RampDefs

/-! Continuity of integrating a parameter-dependent density on the
clipped cell, including empty cells and simultaneous clipping events. -/

open MeasureTheory Set Function Filter
open scoped Topology
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ}

theorem measurable_clip (x : Cell d m) (t : ℝ) : MeasurableSet (productBox x t) :=
  MeasurableSet.univ_pi fun i ↦ (segment_measurable (x i)).inter measurableSet_Ioo

private theorem clip_subset_cube (x : Cell d m) (t : ℝ) :
    productBox x t ⊆ Icc (0 : Pt d) 1 := by
  intro y hy
  have h (i : Fin d) : y i ∈ Ioo (0:ℝ) 1 :=
    segment_sub (x i) (hy i (mem_univ i)).1
  exact ⟨fun i ↦ (h i).1.le, fun i ↦ (h i).2.le⟩

theorem ae_clip_stable (x : Cell d m) (t : ℝ) :
    ∀ᵐ y : Pt d, ∀ᶠ s in 𝓝 t, y ∈ productBox x s ↔ y ∈ productBox x t := by
  have hne : ∀ᵐ y : Pt d, ∀ i, y i ≠ t := by
    rw [ae_all_iff, volume_pi]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (i := i)).eventually (show ∀ᵐ z : ℝ, z ≠ t by simp [ae_iff])
  filter_upwards [hne] with y hy
  have hall : ∀ᶠ s in 𝓝 t, ∀ i, y i < s ↔ y i < t := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases lt_or_gt_of_ne (hy i) with h | h
    · filter_upwards [eventually_gt_nhds h] with s hs using iff_of_true hs h
    · filter_upwards [eventually_lt_nhds h] with s hs using iff_of_false hs.not_gt h.not_gt
  filter_upwards [hall] with s hs
  simp only [productBox, span, mem_univ_pi, mem_inter_iff, mem_Ioo, hs]

/-- At any fixed time the moving faces have measure zero. On the complement
their indicators are locally constant, and the density has an integrable
local majorant by compactness of the closed unit cube. -/
theorem box_param_continuous (x : Cell d m) {g : ℝ → Pt d → ℝ}
    (hg : Continuous (uncurry g)) :
    Continuous (fun t : ℝ => ∫ u in productBox x t, g t u) := by
  let F := fun t ↦ (productBox x t).indicator (g t)
  have heq (s : ℝ) : (∫ u in productBox x s, g s u) = ∫ u, F s u :=
    (integral_indicator (measurable_clip x s)).symm
  simp_rw [heq]
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let K := Icc (0 : Pt d) 1
  have hK : IsCompact K := isCompact_Icc
  have ht : IsCompact (Icc (t-1) (t+1)) := isCompact_Icc
  obtain ⟨C, hC⟩ := (ht.prod hK).exists_bound_of_continuousOn hg.continuousOn
  have hI : Integrable (K.indicator (fun _ ↦ |C|)) (volume : Measure (Pt d)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine continuousAt_of_dominated (F := F) ?_ ?_ hI ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hgs : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
    exact hgs.aestronglyMeasurable.indicator (measurable_clip x s)
  · filter_upwards [Icc_mem_nhds (show t-1 < t by linarith)
      (show t < t+1 by linarith)] with s hs
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ productBox x s
    · have hyK : y ∈ K := clip_subset_cube x s hy
      simp only [F, indicator_of_mem hy, indicator_of_mem hyK]
      exact (hC (s,y) ⟨hs, hyK⟩).trans (le_abs_self C)
    · simp only [F, indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  · filter_upwards [ae_clip_stable x t] with y hy
    by_cases ht : y ∈ productBox x t
    · have hgy : Continuous (fun s ↦ g s y) := hg.comp (continuous_id.prodMk continuous_const)
      refine hgy.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hy] with s hs using indicator_of_mem (hs.mpr ht) _
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hy] with s hs using indicator_of_notMem (mt hs.mp ht) _

theorem box_continuous (x : Cell d m) {g : Pt d → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ => ∫ y in productBox x t, g y) :=
  box_param_continuous x (g := fun _ ↦ g) (hg.comp continuous_snd)

end JointEntropy.Grid.Ramp
