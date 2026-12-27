import JointEntropy.Bounded

/-!
A minimizing comparison prefix on the unit interval. Only the minimum
value is used as a function of the prices; no measurable choice of a
particular minimizer is needed.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace JointEntropy

def minFee (A : Set ℝ) (c d : ℝ) : ℝ :=
  ⨅ t : Icc (0:ℝ) 1, c * volume.real (A \ Ioo 0 t.val) + d * volume.real (Ioo 0 t.val \ A)

variable {A : Set ℝ}

private theorem overlap_continuous (hs : A ⊆ Ioo 0 1) :
    Continuous (fun t : ℝ => volume.real (A ∩ Ioo 0 t)) := by
  let g := fun t : ℝ => volume.real (A ∩ Ioo 0 t)
  have hfin (t : ℝ) : volume (A ∩ Ioo 0 t) ≠ ∞ :=
    measure_ne_top_of_subset (inter_subset_left.trans hs) measure_Ioo_lt_top.ne
  have hd (x y : ℝ) : g x - g y ≤ |x-y| := by
    rcases le_total x y with h | h
    · exact (sub_nonpos.mpr (measureReal_mono
        (inter_subset_inter_right A (Ioo_subset_Ioo_right h)) (hfin y))).trans (abs_nonneg _)
    have hsub : A ∩ Ioo 0 x ⊆ (A ∩ Ioo 0 y) ∪ Ico y x := by
      rintro z ⟨hz, h0, hx⟩
      rcases lt_or_ge z y with hy | hy
      · exact Or.inl ⟨hz, h0, hy⟩
      · exact Or.inr ⟨hy, hx⟩
    have h' := (measureReal_mono (μ := volume) hsub
      (measure_union_lt_top (lt_top_iff_ne_top.mpr (hfin y)) measure_Ico_lt_top).ne).trans
      (measureReal_union_le _ _)
    rw [Real.volume_real_Ico_of_le h] at h'
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    unfold g
    linarith only [h']
  have hl : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨hd x y, (hd y x).trans_eq (abs_sub_comm y x)⟩
  exact hl.continuous

/-- Continuity in the cut, including the two endpoints. -/
theorem prefix_cost_continuous (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ) :
    ContinuousOn (fun t => c * volume.real (A \ Ioo 0 t) +
      d * volume.real (Ioo 0 t \ A)) (Icc (0:ℝ) 1) := by
  have ho := overlap_continuous hs
  have h : Continuous (fun t : ℝ => c * (volume.real A - volume.real (A ∩ Ioo 0 t)) +
      d * (t - volume.real (A ∩ Ioo 0 t))) :=
    (continuous_const.mul (continuous_const.sub ho)).add
      (continuous_const.mul (continuous_id'.sub ho))
  apply h.continuousOn.congr
  intro t ht
  have hx := measureReal_inter_add_sdiff (μ := volume) (t := Ioo 0 t) measurableSet_Ioo
    (measure_ne_top_of_subset hs measure_Ioo_lt_top.ne)
  have hy := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 t) hA measure_Ioo_lt_top.ne
  rw [inter_comm, Real.volume_real_Ioo_of_le ht.1, sub_zero] at hy
  dsimp only
  rw [← hx, add_sub_cancel_left, show t - volume.real (A ∩ Ioo 0 t) =
    volume.real (Ioo 0 t \ A) by linarith only [hy]]

private theorem prefix_min (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ) :
    IsLeast (range (fun t : Icc (0:ℝ) 1 =>
      c * volume.real (A \ Ioo 0 t.val) + d * volume.real (Ioo 0 t.val \ A)))
      (minFee A c d) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (prefix_cost_continuous hA hs c d)
  have h : IsLeast (range (fun t : Icc (0:ℝ) 1 =>
      c * volume.real (A \ Ioo 0 t.val) + d * volume.real (Ioo 0 t.val \ A)))
      (c * volume.real (A \ Ioo 0 t) + d * volume.real (Ioo 0 t \ A)) := by
    refine ⟨⟨⟨t, ht⟩, rfl⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hmin s.property
  rw [minFee, iInf, h.csInf_eq]
  exact h

theorem minFee_attained (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, minFee A c d =
      c * volume.real (A \ Ioo 0 t) + d * volume.real (Ioo 0 t \ A) := by
  obtain ⟨t, ht⟩ := (prefix_min hA hs c d).1
  exact ⟨t.val, t.property, ht.symm⟩

theorem minFee_le (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) (c d : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    minFee A c d ≤ c * volume.real (A \ Ioo 0 t) + d * volume.real (Ioo 0 t \ A) :=
  (prefix_min hA hs c d).2 ⟨⟨t, ht⟩, rfl⟩

private theorem minFee_price_difference (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1)
    (c d c' d' : ℝ) :
    minFee A c d - minFee A c' d' ≤ |c-c'| + |d-d'| := by
  obtain ⟨t, ht, he⟩ := minFee_attained hA hs c' d'
  have hbound {B : Set ℝ} (hB : B ⊆ Ioo 0 1) (x : ℝ) :
      x * volume.real B ≤ |x| := by
    have hvol := measureReal_mono (μ := volume) hB measure_Ioo_lt_top.ne
    rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero] at hvol
    exact (mul_le_mul_of_nonneg_right (le_abs_self x) measureReal_nonneg).trans
      (mul_le_of_le_one_right (abs_nonneg x) hvol)
  have h₁ := hbound (show A \ Ioo 0 t ⊆ Ioo 0 1 from sdiff_subset.trans hs) (c-c')
  have h₂ := hbound (show Ioo 0 t \ A ⊆ Ioo 0 1 from
    sdiff_subset.trans (Ioo_subset_Ioo_right ht.2)) (d-d')
  linarith only [he, minFee_le hA hs c d ht, h₁, h₂]

/-- Joint continuity, even for prices outside the positive quadrant. -/
theorem minFee_continuous (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    Continuous (fun p : ℝ × ℝ => minFee A p.1 p.2) := by
  refine Metric.continuous_iff.mpr fun y ε hε => ⟨ε/2, half_pos hε, fun x hx => ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hx
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h₁ := minFee_price_difference hA hs x.1 x.2 y.1 y.2
  have h₂ := minFee_price_difference hA hs y.1 y.2 x.1 x.2
  rw [abs_sub_comm y.1, abs_sub_comm y.2] at h₂
  constructor <;> linarith only [hx.1, hx.2, h₁, h₂]

theorem minFee_measurable (hA : MeasurableSet A) (hs : A ⊆ Ioo 0 1) :
    Measurable (fun s : ℝ => minFee A (1-s) s) :=
  ((minFee_continuous hA hs).comp
    ((continuous_const.sub continuous_id').prodMk continuous_id')).measurable

/-- Clipping a prefix at 1 can only reduce its excess length. Thus restricting
to a compact interval preserves the original displacement. -/
theorem minFee_eq_height_of_nonneg (hs : A ⊆ Ioo 0 1) {d : ℝ} (hd : 0 ≤ d) :
    minFee A (Real.log 2) d = 2 * Real.log 2 * height d A := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f (t : ℝ) := Real.log 2 * volume.real (A \ Ioo 0 t) + d * volume.real (Ioo 0 t \ A)
  have hb (t : ℝ) : 0 ≤ f t :=
    add_nonneg (mul_nonneg hc.le measureReal_nonneg) (mul_nonneg hd measureReal_nonneg)
  rw [height, mul_div_cancel₀ _ (by positivity : (2:ℝ) * Real.log 2 ≠ 0)]
  change (⨅ t : Icc (0:ℝ) 1, f t.val) = ⨅ t : Ici (0:ℝ), f t.val
  apply le_antisymm
  · refine le_ciInf fun t => ?_
    let u : Icc (0:ℝ) 1 := ⟨min t.val 1, le_min t.property zero_le_one, min_le_right _ _⟩
    refine (ciInf_le (f := fun t : Icc (0:ℝ) 1 => f t.val)
      ⟨0, by rintro _ ⟨s, rfl⟩; exact hb _⟩ u).trans ?_
    change f (min t.val 1) ≤ f t.val
    rcases le_total t.val 1 with ht | ht
    · rw [min_eq_left ht]
    have hsub := Ioo_subset_Ioo_right (b := (0:ℝ)) ht
    have hfin : volume (Ioo 0 t.val \ A) ≠ ∞ :=
      measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
    unfold f
    rw [min_eq_right ht, sdiff_eq_empty.mpr hs, sdiff_eq_empty.mpr (hs.trans hsub)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (measureReal_mono (sdiff_subset_sdiff hsub (Subset.refl A)) hfin) hd)
  · refine le_ciInf fun t => ?_
    exact ciInf_le (f := fun t : Ici (0:ℝ) => f t.val)
      ⟨0, by rintro _ ⟨s, rfl⟩; exact hb _⟩ ⟨t.val, t.property.1⟩

theorem minFee_eq_height (hs : A ⊆ Ioo 0 1) :
    minFee A (Real.log 2) 0.173 = 2 * Real.log 2 * height 0.173 A :=
  minFee_eq_height_of_nonneg hs (by norm_num)

end JointEntropy
end
