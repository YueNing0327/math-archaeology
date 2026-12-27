import JointEntropy.RampBoxDerivative
import JointEntropy.RampRootStable
import JointEntropy.RampRootPoint

/-! Differentiation of the moving-height integral. The increment of the
integrand is integrated over the *new* cell. Its quotient is dominated
by the fixed unit cube, including at simultaneous moving faces. -/

open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {t p : ℝ}

/-- Interior term in the moving-domain rule for uniformly bounded slopes. -/
theorem box_increment_deriv (x : Cell d m) {f : ℝ → Pt d → ℝ} {v : Pt d → ℝ}
    (hf : ∀ s, Continuous (f s)) (hd : ∀ y, HasDerivAt (fun s => f s y) (v y) t)
    (hb : ∀ᶠ s in 𝓝 t, ∀ y, |f s y - f t y| ≤ |s-t|) :
    HasDerivAt (fun s => ∫ y in productBox x s, f s y - f t y)
      (∫ y in productBox x t, v y) t := by
  let S (s : ℝ) := (productBox x s).indicator (fun y => (f s y - f t y)/(s-t))
  have hmeas (s : ℝ) : Measurable (S s) :=
    ((hf s).sub (hf t)).measurable.div_const _ |>.indicator (box_indicator_meas x s)
  have heq : slope (fun s => ∫ y in productBox x s, f s y - f t y) t =
      fun s => ∫ y, S s y := by
    funext s
    rw [slope_def_field, integral_indicator (box_indicator_meas x s), integral_div]
    simp only [sub_self, integral_zero, sub_zero]
  have hi : Integrable ((unit d).indicator (fun _ => (1:ℝ))) (volume : Measure (Pt d)) :=
    (unit_integrable (continuous_const (y := (1:ℝ)))).integrable_indicator (unit_measurable d)
  rw [hasDerivAt_iff_tendsto_slope, heq, ← integral_indicator (box_indicator_meas x t)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun s => (hmeas s).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ productBox x s
    · have hst : s ≠ t := hne
      simp only [S, indicator_of_mem hy, indicator_of_mem (box_indicator_sub x s hy), Real.norm_eq_abs,
        abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hst))]
      exact hs y
    · simp only [S, indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · filter_upwards [box_indicator_stable x t] with y hy
    have hys := hy.filter_mono (nhdsWithin_le_nhds (s := ({t}ᶜ : Set ℝ)))
    by_cases hyt : y ∈ productBox x t
    · rw [indicator_of_mem hyt]
      refine (hd y).tendsto_slope.congr' ?_
      filter_upwards [hys] with s hs
      simp only [S, indicator_of_mem (hs.mpr hyt), slope_def_field]
    · rw [indicator_of_notMem hyt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hys] with s hs
      exact (indicator_of_notMem (mt hs.mp hyt) _).symm

/-- The sum of the interior derivative and all moving faces. -/
theorem box_moving_deriv {i : Fin m} (x : Cell (d+1) m) (h : t ∈ segment i)
    {f : ℝ → Pt (d+1) → ℝ} {v : Pt (d+1) → ℝ}
    (hf : ∀ s, Continuous (f s)) (hd : ∀ y, HasDerivAt (fun s => f s y) (v y) t)
    (hb : ∀ᶠ s in 𝓝 t, ∀ y, |f s y - f t y| ≤ |s-t|) :
    HasDerivAt (fun s => ∫ y in productBox x s, f s y)
      ((∫ y in productBox x t, v y) + ∑ k : Fin (d+1),
        if x k = i then ∫ u in productBox (fun j => x (k.succAbove j)) t,
          f t (k.insertNth t u)
        else 0) t := by
  refine ((box_increment_deriv x hf hd hb).fun_add
    (box_deriv x h (hf t))).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have hi (r : ℝ) := (unit_integrable (hf r)).mono_set (box_indicator_sub x s)
  simp only [integral_sub (hi s) (hi t), sub_add_cancel]

/-- At a regular ramp time the physical height moves up to a and then
freezes, while the domain may continue to acquire several moving faces. -/
theorem root_deriv {c : Pt (d+1)} {i : Fin m} (hp : 1 < p) (hc : 0 ≤ c)
    (x : Cell (d+1) m) (h : t ∈ segment i) {a : ℝ} (ha : 0 ≤ a) (hne : a ≠ t) :
    HasDerivAt (fun s => ∫ y in productBox x s, rootCost p c (min a s) y)
      ((if t < a then ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t)) else 0) +
        ∑ k : Fin (d+1), if x k = i then
          ∫ u in productBox (fun j => x (k.succAbove j)) t,
            rootCost p c (min a t) (k.insertNth t u)
        else 0) t := by
  have ht := (segment_sub i h).1
  let v := fun y : Pt (d+1) =>
    if t < a then disc p (powerSum p c (fun j => y j/t)) else 0
  have hd (y : Pt (d+1)) : HasDerivAt (fun s => rootCost p c (min a s) y) (v y) t := by
    unfold v
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right hlt.not_gt]
      refine (hasDerivAt_const t (rootCost p c a y)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hlt] with s hs
      rw [min_eq_left hs.le]
    · rw [ite_eq_left hgt]
      refine (root_point_deriv hp hc ht y).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hgt] with s hs
      rw [min_eq_right hs.le]
  have hb : ∀ᶠ s in 𝓝 t, ∀ y, |rootCost p c (min a s) y - rootCost p c (min a t) y| ≤
      |s-t| := by
    filter_upwards [eventually_gt_nhds ht] with s hs y
    rcases ha.eq_or_lt with rfl | ha'
    · rw [min_eq_left hs.le, min_eq_left ht.le, sub_self, abs_zero]
      exact abs_nonneg _
    · refine (root_point_lipschitz hp hc (lt_min ha' ht) (lt_min ha' hs) y).trans ?_
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (s-t))] using
        abs_min_sub_min_le_max a s a t
  have hm := box_moving_deriv x h (f := fun s => rootCost p c (min a s))
    (fun s => rootCost_continuous hp c (min a s)) hd hb
  by_cases hta : t < a
  · simpa only [v, hta, ite_true] using hm
  · simpa only [v, hta, ite_false, integral_zero] using hm

end JointEntropy.Grid.Ramp
