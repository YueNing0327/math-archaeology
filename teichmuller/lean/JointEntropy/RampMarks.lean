import JointEntropy.RampDefs

/-! Distinct levels of a finite stack, with no ordering assumptions on the
labels. Each layer uses an open lower and closed upper endpoint. Ties thus
contribute a single layer, and the first layer starts at zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Ramp

variable {m : ℕ} {f : Fin m → ℝ} {x t : ℝ}

private theorem mark_iff {h : ℝ} : h ∈ marks f ↔ h ∈ range f := by
  simp [marks, mem_range]

private theorem floor_greatest (f : Fin m → ℝ) (h : ℝ) :
    IsGreatest (insert 0 (range f ∩ Iio h)) (floorAt f h) :=
  (insert_nonempty _ _).isGreatest_csSup (((finite_range f).inter_of_left _).insert _)

theorem floor_mem (f : Fin m → ℝ) (h : ℝ) :
    floorAt f h ∈ insert 0 (range f ∩ Iio h) :=
  (floor_greatest f h).1

theorem floor_le (hf : ∀ i, 0 ≤ f i) {h : ℝ} (hh : h ∈ marks f) :
    floorAt f h ∈ Icc 0 h := by
  refine ⟨(floor_greatest f h).2 (mem_insert _ _), ?_⟩
  rcases floor_mem f h with he | hg
  · obtain ⟨i, hi⟩ := mark_iff.mp hh
    exact he.le.trans ((hf i).trans_eq hi)
  · exact (mem_Iio.mp hg.2).le

theorem floorAt_lt (f : Fin m → ℝ) {h : ℝ} (ht : 0 < h) :
    floorAt f h < h := by
  rcases floor_mem f h with he | hg
  · exact he.trans_lt ht
  · exact hg.2

theorem le_floorAt {i : Fin m} {h : ℝ} (hi : f i < h) : f i ≤ floorAt f h :=
  (floor_greatest f h).2 (.inr ⟨mem_range_self i, hi⟩)

private theorem earlier_le_floor {b h : ℝ} (hb : b ∈ marks f) (hbh : b < h) :
    b ≤ floorAt f h :=
  (floor_greatest f h).2 (.inr ⟨mark_iff.mp hb, hbh⟩)

theorem mark_unique (_hf : ∀ i, 0 ≤ f i) (hx : 0 < x) (hy : ∃ i, x ≤ f i) :
    ∃! h, h ∈ marks f ∧ x ∈ Ioc (floorAt f h) h := by
  obtain ⟨i, hi⟩ := hy
  have hne : (range f ∩ Ici x).Nonempty := ⟨f i, mem_range_self i, hi⟩
  let h := sInf (range f ∩ Ici x)
  have hleast : IsLeast (range f ∩ Ici x) h :=
    hne.isLeast_csInf ((finite_range f).inter_of_left _)
  have hh := hleast.1
  have hmin := hleast.2
  have hm : h ∈ marks f := mark_iff.mpr hh.1
  refine ⟨h, ⟨hm, ?_, hh.2⟩, ?_⟩
  · rcases floor_mem f h with he | hg
    · exact he.trans_lt hx
    · exact lt_of_not_ge fun hle =>
        (mem_Iio.mp hg.2).not_ge (hmin ⟨hg.1, hle⟩)
  · rintro k ⟨hk, hl, hu⟩
    exact le_antisymm (le_of_not_gt fun he => hl.not_ge
      ((mem_Ici.mp hh.2).trans (earlier_le_floor hm he))) (hmin ⟨mark_iff.mp hk, hu⟩)

theorem stack_eq (_hf : ∀ i, 0 ≤ f i) {h : ℝ} (_hh : h ∈ marks f)
    (hx : x ∈ Ioc (floorAt f h) h) : stack f h = stack f x := by
  ext i
  change h ≤ f i ↔ x ≤ f i
  refine ⟨fun hi => hx.2.trans hi, fun hi => ?_⟩
  exact le_of_not_gt fun hlt => hx.1.not_ge (hi.trans (le_floorAt hlt))

theorem exists_cover (hf : ∀ i, 0 ≤ f i) {i : Fin m} (hx : 0 < x) (hi : x ≤ f i) :
    ∃ h ∈ marks f, h ≤ f i ∧ x ∈ Ioc (floorAt f h) h := by
  obtain ⟨h, ⟨hh, hm⟩, _⟩ := mark_unique hf hx ⟨i,hi⟩
  exact ⟨h, hh, le_of_not_gt fun hlt => hm.1.not_ge (hi.trans (le_floorAt hlt)), hm⟩

theorem thick_bounds (hf : ∀ i, 0 ≤ f i) {h : ℝ} (hh : h ∈ marks f) (ht : 0 ≤ t) :
    thick f h t ∈ Icc 0 (min h t) :=
  ⟨sub_nonneg.mpr (min_le_min_right t (floor_le hf hh).2),
    sub_le_self _ (le_min (floor_le hf hh).1 ht)⟩

theorem thick_zero (hf : ∀ i, 0 ≤ f i) (t : ℝ) : thick f 0 t = 0 := by
  have hz : floorAt f 0 = 0 := by
    rcases floor_mem f 0 with he | ⟨⟨i, hi⟩, hn⟩
    · exact he
    · exact ((mem_Iio.mp hn).not_ge (hi ▸ hf i)).elim
  simp [thick, hz]

/-- Clipped layers form a partition up to the clipped height. This
identity is also valid when the top layer collapses to zero. -/
theorem thick_sum (hf : ∀ i, 0 ≤ f i) (ht : 0 ≤ t) (j : Fin m) :
    ∑ h ∈ marks f, (if h ≤ f j then thick f h t else 0) = min (f j) t := by
  let levels := (marks f).filter fun h => h ≤ f j
  let layer := fun h => Ioc (min (floorAt f h) t) (min h t)
  have hdis : (↑levels : Set ℝ).PairwiseDisjoint layer := by
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact Ioc_disjoint_Ioc_of_le (min_le_min_right t
        (earlier_le_floor (Finset.mem_filter.mp ha).1 h))
    · exact (Ioc_disjoint_Ioc_of_le (min_le_min_right t
        (earlier_le_floor (Finset.mem_filter.mp hb).1 h))).symm
  have hcover : (⋃ h ∈ levels, layer h) = Ioc 0 (min (f j) t) := by
    ext y
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨h, hh, hy⟩
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hh
      exact ⟨lt_of_le_of_lt (le_min (floor_le hf h₁).1 ht) hy.1,
        le_trans hy.2 (min_le_min_right t h₂)⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨hyf, hyt⟩ := le_min_iff.mp hy'
      obtain ⟨h, hh, hhf, hl, hu⟩ := exists_cover hf hy hyf
      exact ⟨h, Finset.mem_filter.mpr ⟨hh, hhf⟩,
        lt_of_le_of_lt (min_le_left _ _) hl, le_min hu hyt⟩
  rw [← Finset.sum_filter]
  calc
    _ = ∑ h ∈ levels, volume.real (layer h) := by
        refine Finset.sum_congr rfl fun h hh => ?_
        exact (Real.volume_real_Ioc_of_le
          (min_le_min_right t (floor_le hf (Finset.mem_filter.mp hh).1).2)).symm
    _ = volume.real (⋃ h ∈ levels, layer h) :=
      (measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ioc)
        (fun _ _ => measure_Ioc_lt_top.ne)).symm
    _ = _ := by rw [hcover, Real.volume_real_Ioc_of_le (le_min (hf j) ht), sub_zero]

/-- Away from a mark and zero only the unique current layer can grow.
At a zero-height mark even the entire clipped layer vanishes. -/
theorem thick_deriv (hf : ∀ i, 0 ≤ f i) {h : ℝ} (hh : h ∈ marks f)
    (ht : 0 < t) (hne : t ∉ marks f) :
    HasDerivAt (thick f h) (if t ∈ Ioc (floorAt f h) h then (1:ℝ) else 0) t := by
  have hl := (floor_le hf hh).2
  have hd : t ≠ floorAt f h := by
    intro he
    rcases floor_mem f h with hz | hg
    · exact ht.ne' (he.trans hz)
    · exact hne (he.symm ▸ mark_iff.mpr hg.1)
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · rw [ite_eq_right (show t ∉ Ioc (floorAt f h) h from fun hm => hlt.asymm hm.1)]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy
    rw [thick, min_eq_right (hy.le.trans hl), min_eq_right hy.le, sub_self]
  rcases lt_or_gt_of_ne (show t ≠ h from fun he => hne (he.symm ▸ hh)) with hlt | hgt'
  · rw [ite_eq_left (show t ∈ Ioc (floorAt f h) h from ⟨hgt, hlt.le⟩)]
    refine ((hasDerivAt_id' t).sub_const (floorAt f h)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt, lt_mem_nhds hgt] with y hy hy'
    rw [thick, min_eq_right hy.le, min_eq_left hy'.le]
  · rw [ite_eq_right (show t ∉ Ioc (floorAt f h) h from fun hm => hgt'.not_ge hm.2)]
    refine (hasDerivAt_const t (h-floorAt f h)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt'] with y hy
    rw [thick, min_eq_left hy.le, min_eq_left (hl.trans hy.le)]

end JointEntropy.Grid.Ramp
