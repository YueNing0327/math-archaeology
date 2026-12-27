import JointEntropy.RampDefs

/-! Lengths in a growing grid. A segment is counted only up to the physical
cut t. Between grid points exactly one width varies, with slope one. -/

noncomputable section
open MeasureTheory Set
open scoped Classical Topology
namespace JointEntropy.Grid.Ramp

variable {m : ℕ} {i : Fin m} {t : ℝ}

theorem span_measurable (i : Fin m) (t : ℝ) : MeasurableSet (span i t) :=
  (segment_measurable i).inter measurableSet_Ioo

theorem cut_measurable (A : Set (Fin m)) (t : ℝ) : MeasurableSet (cut A t) :=
  (strip_measurable A).inter measurableSet_Ioo

theorem width_nonneg (i : Fin m) (t : ℝ) : 0 ≤ width i t := measureReal_nonneg

theorem width_formula (i : Fin m) (t : ℝ) :
    width i t = max (min (((i.val:ℝ)+1)/m) t - (i.val:ℝ)/m) 0 := by
  rw [width, span, segment, Ioo_inter_Ioo,
    max_eq_left (by positivity : (0:ℝ) ≤ (i.val:ℝ)/m), Real.volume_real_Ioo]

theorem width_continuous (i : Fin m) : Continuous (width i) := by
  rw [funext (width_formula i)]
  fun_prop

theorem width_one (i : Fin m) : width i 1 = 1/(m:ℝ) := by
  rw [width, span, inter_eq_self_of_subset_left (segment_sub i), segment_length]

private theorem width_inside (h : t ∈ segment i) : width i t = t - (i.val:ℝ)/m := by
  rw [width_formula, min_eq_right h.2.le, max_eq_left (sub_nonneg.mpr h.1.le)]

theorem width_pos (h : t ∈ segment i) : 0 < width i t := by
  rw [width_inside h]
  exact sub_pos.mpr h.1

private theorem grid_order {i j : Fin m} (h : i < j) :
    ((i.val:ℝ)+1)/m ≤ (j.val:ℝ)/m :=
  div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) (by positivity)

theorem width_deriv (h : t ∈ segment i) (j : Fin m) :
    HasDerivAt (width j) (if j=i then 1 else 0) t := by
  have ht : segment i ∈ 𝓝 t := isOpen_Ioo.mem_nhds h
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    refine (hasDerivAt_const t (1/(m:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ht] with x hx
    have hsub : segment j ⊆ Ioo 0 x :=
      Ioo_subset_Ioo (by positivity) ((grid_order hj).trans hx.1.le)
    rw [width, span, inter_eq_self_of_subset_left hsub, segment_length]
  · rw [ite_eq_left rfl]
    refine ((hasDerivAt_id' t).sub_const ((j.val:ℝ)/m)).congr_of_eventuallyEq ?_
    filter_upwards [ht] with x hx using width_inside hx
  · rw [ite_eq_right hj.ne']
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ht] with x hx
    rw [width_formula]
    exact max_eq_right (sub_nonpos.mpr
      ((min_le_right _ x).trans (hx.2.le.trans (grid_order hj))))

private theorem cut_finite (A : Set (Fin m)) (t : ℝ) : volume (cut A t) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne

theorem width_le_len {A : Set (Fin m)} (hi : i ∈ A) (t : ℝ) : width i t ≤ len A t :=
  measureReal_mono (fun _ hx => ⟨mem_strip.mpr ⟨i, hi, hx.1⟩, hx.2⟩) (cut_finite A t)

theorem len_mono (A : Set (Fin m)) : Monotone (len A) := by
  intro t s h
  exact measureReal_mono (show cut A t ⊆ cut A s from
    inter_subset_inter (Subset.refl _) (Ioo_subset_Ioo_right h)) (cut_finite A s)

theorem len_bounds (A : Set (Fin m)) (ht : 0 ≤ t) : len A t ∈ Icc (0:ℝ) t :=
  ⟨measureReal_nonneg, (measureReal_mono (μ := volume)
    (show cut A t ⊆ Ioo (0:ℝ) t from inter_subset_right) measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo_of_le ht, sub_zero])⟩

theorem len_one (A : Set (Fin m)) : len A 1 = frac A := by
  rw [len, cut, inter_eq_self_of_subset_left (strip_sub A), strip_volume]

private theorem len_finset (A : Set (Fin m)) (t : ℝ) :
    len A t = ∑ i ∈ A.toFinset, width i t := by
  have he : cut A t = ⋃ i ∈ A.toFinset, span i t := by
    ext x
    simp only [cut, mem_inter_iff, mem_strip, mem_iUnion, mem_toFinset, span]
    grind
  have hd : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint (fun i => span i t) :=
    fun _ _ _ _ h => (segment_disjoint h).mono inter_subset_left inter_subset_left
  rw [len, he, measureReal_biUnion_finset hd (fun i _ => span_measurable i t)
    (fun _ _ => measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)]
  rfl

theorem len_sum (A : Set (Fin m)) (t : ℝ) :
    len A t = ∑ i, A.indicator (fun j => width j t) i := by
  rw [len_finset]
  simpa only [Set.coe_toFinset] using
    (Finset.sum_indicator_subset (fun j => width j t) (Finset.subset_univ A.toFinset)).symm

theorem len_continuous (A : Set (Fin m)) : Continuous (len A) := by
  rw [funext (len_finset A)]
  exact continuous_finsetSum _ fun i _ => width_continuous i

theorem len_deriv (h : t ∈ segment i) (A : Set (Fin m)) :
    HasDerivAt (len A) (if i ∈ A then 1 else 0) t := by
  rw [funext (len_finset A)]
  simpa only [Finset.sum_ite_eq', mem_toFinset] using
    (HasDerivAt.fun_sum (u := A.toFinset) fun j _ => width_deriv h j)

end JointEntropy.Grid.Ramp
