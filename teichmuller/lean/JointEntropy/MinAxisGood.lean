import JointEntropy.MinAxisDefs

/-! A row with no displacement is an initial block of whole cells.
The pointwise statements use open cells, not an a.e. representative. -/

open Set MeasureTheory
namespace JointEntropy.Grid.MinAxis
open JointEntropy.Cross

variable {m : ℕ} {X : Set (Fin m)} {x y : ℝ} {i : Fin m}

theorem bad_nonempty (h : bad X) : nz X := by
  have hl := lt_of_lt_of_le h (height_at_bounds (d := 0.173) (by norm_num) (strip X)).2
  rw [strip_volume] at hl
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by positivity)).mp hl) hc.le

private theorem good_exact (h : ¬bad X) :
    volume.real (strip X \ Ioo 0 (frac X)) = 0 ∧
      volume.real (Ioo 0 (frac X) \ strip X) = 0 := by
  obtain ⟨t, ht, he⟩ := minFee_attained (strip_measurable X) (strip_sub X) (Real.log 2) 0.173
  have hh : height 0.173 (strip X) = 0 :=
    le_antisymm (le_of_not_gt h) (height_at_bounds (by norm_num) _).1
  rw [minFee_eq_height (strip_sub X), hh, mul_zero] at he
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := add_eq_zero_iff_of_nonneg (mul_nonneg hc.le
    (measureReal_nonneg (μ := volume) (s := strip X \ Ioo 0 t)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.173)
    (measureReal_nonneg (μ := volume) (s := Ioo 0 t \ strip X)))
  have ha := (mul_eq_zero.mp (hn.mp he.symm).1).resolve_left hc.ne'
  have hb := (mul_eq_zero.mp (hn.mp he.symm).2).resolve_left (by norm_num)
  have hs := measureReal_inter_add_sdiff (μ := volume) (t := Ioo 0 t) measurableSet_Ioo
    (measure_ne_top_of_subset (strip_sub X) measure_Ioo_lt_top.ne)
  have hp := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 t) (strip_measurable X)
    measure_Ioo_lt_top.ne
  rw [ha, add_zero, strip_volume] at hs
  rw [inter_comm, hb, add_zero, Real.volume_real_Ioo_of_le ht.1, sub_zero, hs] at hp
  rw [hp]
  exact ⟨ha, hb⟩

private theorem occupied_end (h : ¬bad X) (hi : i ∈ X) : edgeTop i ≤ frac X := by
  by_contra! ht
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : (i.val:ℝ) / m < edgeTop i :=
    div_lt_div_of_pos_right (by linarith) hm
  have hb := max_lt ha ht
  have hsub : Ioo (max ((i.val:ℝ) / m) (frac X)) (edgeTop i) ⊆ strip X \ Ioo 0 (frac X) := by
    intro z hz
    exact ⟨mem_strip.mpr ⟨i, hi, (max_lt_iff.mp hz.1).1, hz.2⟩,
      fun hz' => (max_lt_iff.mp hz.1).2.not_ge hz'.2.le⟩
  have hvol := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset (sdiff_subset.trans (strip_sub X)) measure_Ioo_lt_top.ne)
  rw [(good_exact h).1, Real.volume_real_Ioo_of_le hb.le] at hvol
  exact (sub_pos.mpr hb).not_ge hvol

private theorem vacant_start (h : ¬bad X) (hi : i ∉ X) : frac X ≤ (i.val:ℝ)/m := by
  by_contra! ht
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : (i.val:ℝ) / m < edgeTop i :=
    div_lt_div_of_pos_right (by linarith) hm
  have hb := lt_min ha ht
  have hsub : Ioo ((i.val:ℝ) / m) (min (edgeTop i) (frac X)) ⊆ Ioo 0 (frac X) \ strip X := by
    intro z hz
    have hz' : z ∈ segment i := ⟨hz.1, (lt_min_iff.mp hz.2).1⟩
    refine ⟨⟨(segment_sub i hz').1, (lt_min_iff.mp hz.2).2⟩, fun he => ?_⟩
    obtain ⟨j, hj, hjz⟩ := mem_strip.mp he
    exact disjoint_left.mp (segment_disjoint (show i ≠ j from fun e => hi (e ▸ hj))) hz' hjz
  have hvol := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  rw [(good_exact h).2, Real.volume_real_Ioo_of_le hb.le] at hvol
  exact (sub_pos.mpr hb).not_ge hvol

theorem good_lower (h : ¬bad X) : IsLowerSet X := by
  intro j i hij hj
  by_contra hi
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hv : (i.val:ℝ) ≤ j.val := Nat.cast_le.mpr hij
  have he : (i.val:ℝ)/m < edgeTop j := div_lt_div_of_pos_right (by linarith) hm
  exact he.not_ge ((occupied_end h hj).trans (vacant_start h hi))

theorem good_before (hx : 0 < x) (h : ¬bad X) (hy : y ∈ tile x i) (hi : i ∈ X) :
    y < nlen x X := by
  have hh : y*x ∈ segment i := by simpa [tile, dilation] using hy
  exact (lt_div_iff₀ hx).mpr (hh.2.trans_le (occupied_end h hi))

theorem good_after (hx : 0 < x) (h : ¬bad X) (hy : y ∈ tile x i) (hi : i ∉ X) :
    nlen x X ≤ y := by
  have hh : y*x ∈ segment i := by simpa [tile, dilation] using hy
  exact (div_le_iff₀ hx).mpr ((vacant_start h hi).trans hh.1.le)

/-- For a prefix, every hole is beyond all occupied cells except
for the null grid boundaries. No upper bound on x is needed. -/
theorem good_angle {p x : ℝ} (hp : 1 < p) (hx : 0 < x) (h : ¬bad X) :
    Site.scaled p X x = 0 := by
  have hsub : stretch x X ⊆ Ioo 0 (nlen x X) := by
    intro w hw
    have hmem : w/x⁻¹ ∈ strip X := hw
    obtain ⟨i, hi, hwi⟩ := mem_strip.mp hmem
    exact ⟨(div_pos_iff_of_pos_right (inv_pos.mpr hx)).mp (segment_sub i hwi).1,
      good_before hx h hwi hi⟩
  have hm : MeasurableSet (stretch x X) :=
    (measurable_id'.div_const x⁻¹) (strip_measurable X)
  have he : stretch x X =ᵐ[volume] Ioo 0 (nlen x X) := by
    apply ae_eq_of_subset_of_measure_ge hsub _ hm.nullMeasurableSet measure_Ioo_lt_top.ne
    refine le_of_eq ((measureReal_eq_measureReal_iff measure_Ioo_lt_top.ne
      (measure_ne_top_of_subset hsub measure_Ioo_lt_top.ne)).mp ?_)
    rw [Real.volume_real_Ioo_of_le (show 0 ≤ nlen x X from div_nonneg (frac_mem X).1 hx.le),
      sub_zero, stretch, dilate_volume (inv_pos.mpr hx), strip_volume, nlen, div_eq_inv_mul]
  have hD : Ioo 0 1 \ stretch x X =ᵐ[volume] Ioo 0 1 \ Ioo 0 (nlen x X) := by
    filter_upwards [he] with w hw
    exact and_congr_right fun _ => not_congr hw
  have ha : angle p (stretch x X) = 0 := by
    rw [angle, setIntegral_congr_set hD]
    refine Eq.trans ?_ (integral_zero (α := ℝ) (G := ℝ)
      (μ := volume.restrict (Ioo 0 1 \ Ioo 0 (nlen x X))))
    refine setIntegral_congr_fun (measurableSet_Ioo.diff measurableSet_Ioo) fun w hw => ?_
    have hw' : nlen x X ≤ w := le_of_not_gt fun hl => hw.2 ⟨hw.1.1, hl⟩
    have hz : stretch x X ∩ Ioo w 1 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      exact hz.2.1.not_ge ((hsub hz.1).2.le.trans hw')
    simp [tailLen, hz, ω]
  exact le_antisymm ((congrArg (x * ·) ha).trans (mul_zero x)).le
    (Site.scaled_nonneg hp X hx.le)
end JointEntropy.Grid.MinAxis

