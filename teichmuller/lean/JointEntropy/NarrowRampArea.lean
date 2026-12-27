import JointEntropy.NarrowRampDefs
import JointEntropy.LowPrice
import JointEntropy.RampMarks

/-! Physical area identity for the 1/6-displacement tariff. A band is split
into open rectangles; the finitely many missing heights have product
measure zero. At scale one both the band and the row are clipped at one. -/
noncomputable section
open MeasureTheory Set Function
open JointEntropy.Grid.Ramp (cut span width len marks floorAt thick stack deck
  floor_le mark_unique le_floorAt exists_cover thick_bounds)
namespace JointEntropy.Grid.Narrow.Ramp

variable {m : ℕ} {f : Fin m → ℝ}

private def initialScan (f : Fin m → ℝ) := scan (fun i => Ioo 0 (min (f i) 1))

private theorem initial_exact {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    correctedLength (Ioo 0 a) = a := by
  have hs : Ioo 0 a ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right ha.2
  have he : 2*Real.log 2 * height (1/6) (Ioo 0 a) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by norm_num))) (height_at_bounds (by norm_num) _).1)
    rw [← minFee_eq_height_of_nonneg hs (by norm_num : (0:ℝ) ≤ 1/6)]
    simpa using minFee_le measurableSet_Ioo hs (Real.log 2) (1/6) ha
  rw [correctedLength, he]
  simp [Real.volume_real_Ioo, ha.1]

private theorem price_exact [NeZero m] (P : Low.Tariff) {A : Set (Fin m)} {i : Fin m}
    (hi : i ∈ A) {a : ℝ} (ha : 0 < a) :
    Low.price P (Real.log (correctedLength (strip A) /
      correctedLength (Ioo 0 (min a 1)))) = price P A a 1 := by
  have hv : 0 < volume.real (strip A) := by
    rw [strip_volume, frac]
    exact div_pos (Nat.cast_pos.mpr ((ncard_pos A.toFinite).mpr ⟨i, hi⟩))
      (Nat.cast_pos.mpr (NeZero.pos m))
  have h := lt_min ha zero_lt_one
  have hp : 0 < correctedLength (strip A) := mul_pos hv (Real.exp_pos _)
  rw [initial_exact ⟨h.le, min_le_right _ _⟩, Real.log_div hp.ne' h.ne', correctedLength,
    Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp, price, len, penalty, fee, cut,
    inter_eq_self_of_subset_left (strip_sub _), neg_div, ← sub_eq_add_neg]

private def slab (f : Fin m → ℝ) (h : ℝ) :=
  Ioo (min (floorAt f h) 1) (min h 1)

private def patch (f : Fin m → ℝ) (q : ↥(marks f) × Fin m) :=
  {z : ℝ × ℝ | z.1 ∈ segment q.2 ∧ z.2 ∈ slab f q.1 ∧ q.2 ∈ stack f q.1}

private theorem patch_eq (q : ↥(marks f) × Fin m) (hq : q.2 ∈ stack f q.1) :
    patch f q = segment q.2 ×ˢ slab f q.1 := by
  ext z; simp [patch, hq]

private theorem patch_empty (q : ↥(marks f) × Fin m) (hq : q.2 ∉ stack f q.1) :
    patch f q = ∅ := by
  ext z; simp [patch, hq]

private theorem patch_meas (q : ↥(marks f) × Fin m) : MeasurableSet (patch f q) := by
  by_cases hq : q.2 ∈ stack f q.1
  · rw [patch_eq q hq]
    exact (segment_measurable _).prod measurableSet_Ioo
  · rw [patch_empty q hq]
    exact MeasurableSet.empty

private theorem patch_fin (q : ↥(marks f) × Fin m) :
    (volume.prod volume) (patch f q) ≠ ⊤ := by
  by_cases hq : q.2 ∈ stack f q.1
  · rw [patch_eq q hq, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  · simp [patch_empty q hq]

private theorem slab_bounds (hf : ∀ i, 0 ≤ f i) {h x : ℝ} (hh : h ∈ marks f)
    (hx : x ∈ slab f h) : 0 < x ∧ x < 1 ∧ floorAt f h < x ∧ x < h := by
  have hu := lt_min_iff.mp hx.2
  exact ⟨(le_min (floor_le hf hh).1 zero_le_one).trans_lt hx.1, hu.2,
    (min_lt_iff.mp hx.1).resolve_right hu.2.not_gt, hu.1⟩

private theorem patch_disjoint (hf : ∀ i, 0 ≤ f i) : Pairwise (onFun Disjoint (patch f)) := by
  intro q p hqp
  refine disjoint_left.mpr fun z hq hp => hqp (Prod.ext ?_ ?_)
  · have h := slab_bounds hf q.1.property hq.2.1
    have h' := slab_bounds hf p.1.property hp.2.1
    apply Subtype.ext
    exact (mark_unique hf h.1 ⟨q.2, h.2.2.2.le.trans hq.2.2⟩).unique
      ⟨q.1.property, h.2.2.1, h.2.2.2.le⟩ ⟨p.1.property, h'.2.2.1, h'.2.2.2.le⟩
  · exact by_contra fun h => disjoint_left.mp (segment_disjoint h) hq.1 hp.1

private theorem slab_column (hf : ∀ i, 0 ≤ f i) {h x : ℝ} (hh : h ∈ marks f)
    (hx : x ∈ slab f h) :
    transverse (strip (deck f)) (initialScan f) x = strip (stack f h) := by
  obtain ⟨hx0, hx1, hl, hu⟩ := slab_bounds hf hh hx
  ext y
  constructor
  · rintro ⟨_, hy⟩
    obtain ⟨i, hi, ht⟩ := scan_mem.mp hy
    have hxi : x < f i := (lt_min_iff.mp ht.2).1
    exact mem_strip.mpr ⟨i, le_of_not_gt fun he => hl.not_ge
      (hxi.le.trans (le_floorAt he)), hi⟩
  · intro hy
    obtain ⟨i, hi, ht⟩ := mem_strip.mp hy
    have hxi := hu.trans_le (show h ≤ f i from hi)
    exact ⟨mem_strip.mpr ⟨i, hx0.trans hxi, ht⟩,
      scan_mem.mpr ⟨i, ht, hx0, lt_min hxi hx1⟩⟩

private theorem sheet_eq (hf : ∀ i, 0 ≤ f i) :
    sheet (strip (deck f)) (initialScan f) =
      ((volume : Measure ℝ).prod volume).restrict (⋃ q, patch f q) := by
  have hn : ∀ᵐ x : ℝ, x ∉ marks f := by
    rw [ae_iff]
    simpa using (marks f).finite_toSet.measure_zero volume
  have hn' : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, z.2 ∉ marks f :=
    Measure.quasiMeasurePreserving_snd.ae hn
  rw [sheet, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (show MeasurableSet {z : ℝ × ℝ | z.2 ∈ initialScan f z.1}
      from scan_graph (fun _ => measurableSet_Ioo))]
  apply Measure.restrict_congr_set
  filter_upwards [hn'] with z hz
  constructor
  · rintro ⟨hs, _⟩
    obtain ⟨i, hi, hx⟩ := scan_mem.mp hs
    obtain ⟨hxi,hx1⟩ := lt_min_iff.mp hx.2
    obtain ⟨h,hh,hhi,hl,hu⟩ := exists_cover hf hx.1 hxi.le
    have he : z.2 < h := hu.lt_of_ne (fun he => hz (he.symm ▸ hh))
    exact mem_iUnion.mpr ⟨(⟨h,hh⟩,i), hi, ⟨(min_le_left _ _).trans_lt hl,
      lt_min he hx1⟩, hhi⟩
  · intro hs
    obtain ⟨q, hy, hx, hi⟩ := mem_iUnion.mp hs
    have h := slab_bounds hf q.1.property hx
    have he := h.2.2.2.trans_le (show q.1.val ≤ f q.2 from hi)
    exact ⟨scan_mem.mpr ⟨q.2, hy, h.1, lt_min he h.2.1⟩,
      mem_strip.mpr ⟨q.2, h.1.trans he, hy⟩, mem_univ _⟩

/-- Without any upper bound on the heights the actual sheet at scale one
is the sheet of the clipped initial intervals. -/
theorem plane_area_clipped [NeZero m] (P : Low.Tariff) (hf : ∀ i, 0 ≤ f i) :
    plane P f 1 = area P (strip (deck f)) (scan (fun i => Ioo 0 (min (f i) 1))) := by
  let U := strip (deck f)
  let J := initialScan f
  let F := fun z : ℝ × ℝ => Low.price P
    (Real.log (correctedLength (transverse U J z.2) / correctedLength (J z.1)))
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have he (q : ↥(marks f) × Fin m) :
      EqOn F (fun _ => price P (stack f q.1) (f q.2) 1) (patch f q) := by
    intro z hz
    have h := slab_bounds hf q.1.property hz.2.1
    have hi : q.1.val ≤ f q.2 := hz.2.2
    dsimp only [F, U, J]
    rw [slab_column hf q.1.property hz.2.1, initialScan, scan_eq _ hz.1]
    exact price_exact P hz.2.2 ((h.1.trans h.2.2.2).trans_le hi)
  have hi (q : ↥(marks f) × Fin m) : IntegrableOn F (patch f q) μ :=
    (integrableOn_const (patch_fin q)).congr_fun (he q).symm (patch_meas q)
  change plane P f 1 = (∫ z, F z ∂sheet (strip (deck f)) (initialScan f))
  rw [sheet_eq hf, integral_iUnion_fintype patch_meas (patch_disjoint hf) hi,
    Fintype.sum_prod_type, plane, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [band, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (patch_meas (h,i)) (he (h,i))]
  by_cases hs : i ∈ stack f h
  · have hw : width i 1 = volume.real (segment i) := by
      rw [width, span, inter_eq_self_of_subset_left (segment_sub _)]
    have hb : volume.real (slab f h) = thick f h 1 := by
      rw [slab, Real.volume_real_Ioo]
      exact max_eq_left (thick_bounds hf h.property zero_le_one).1
    rw [patch_eq (h,i) hs, setIntegral_const, smul_eq_mul, measureReal_prod_prod,
      indicator_of_mem hs, hw, hb]
    ring
  · rw [patch_empty (h,i) hs, setIntegral_empty, indicator_of_notMem hs, mul_zero]

/-- The first-projection endpoint uses heights in the unit interval. -/
theorem plane_area [NeZero m] (P : Low.Tariff) (hf : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    plane P f 1 = area P (strip (deck f)) (scan (fun i => Ioo 0 (f i))) := by
  simpa only [min_eq_left (hf1 _)] using plane_area_clipped P hf

end JointEntropy.Grid.Narrow.Ramp
