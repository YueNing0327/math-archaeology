import JointEntropy.MergeSlab

/-! The physical sheet of a finite incidence matrix is the disjoint
union of the occupied open grid rectangles. On such a rectangle its row
and column are constant as sets, not merely equal in length. -/

open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {m : ℕ}

private theorem row_pos [NeZero m] {A : Set (Fin m)} {j : Fin m} (hj : j ∈ A) :
    0 < volume.real (strip A) := by
  rw [strip_volume, frac]
  exact div_pos (Nat.cast_pos.mpr ((ncard_pos A.toFinite).mpr ⟨j, hj⟩))
    (Nat.cast_pos.mpr (NeZero.pos m))

private theorem same_segment {s t : Fin m} {x : ℝ}
    (hs : x ∈ segment s) (ht : x ∈ segment t) : s = t := by
  by_contra h
  exact disjoint_left.mp (segment_disjoint h) hs ht

private theorem matrix_column [NeZero m] (I : Fin m → Set (Fin m)) {t : Fin m}
    {x : ℝ} (hx : x ∈ segment t) :
    transverse (strip {j | 0 < volume.real (strip (I j))})
      (scan (fun j => strip (I j))) x = strip {s | t ∈ I s} := by
  ext y
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨j, hy, hj⟩ := scan_mem.mp h
    obtain ⟨s, hs, hxs⟩ := mem_strip.mp hj
    exact mem_strip.mpr ⟨j, (same_segment hxs hx) ▸ hs, hy⟩
  · intro h
    obtain ⟨j, hj, hy⟩ := mem_strip.mp h
    exact ⟨mem_strip.mpr ⟨j, row_pos (show t ∈ I j from hj), hy⟩,
      scan_mem.mpr ⟨j, hy, mem_strip.mpr ⟨t, hj, hx⟩⟩⟩

private def tile (I : Fin m → Set (Fin m)) (q : Fin m × Fin m) :=
  {z : ℝ × ℝ | z.1 ∈ segment q.1 ∧ z.2 ∈ segment q.2 ∧ q.2 ∈ I q.1}

private theorem tile_eq (I : Fin m → Set (Fin m)) (q : Fin m × Fin m)
    (hq : q.2 ∈ I q.1) : tile I q = segment q.1 ×ˢ segment q.2 := by
  ext z
  simp [tile, hq]

private theorem tile_empty (I : Fin m → Set (Fin m)) (q : Fin m × Fin m)
    (hq : q.2 ∉ I q.1) : tile I q = ∅ := by
  ext z
  simp [tile, hq]

private theorem tile_measurable (I : Fin m → Set (Fin m)) (q : Fin m × Fin m) :
    MeasurableSet (tile I q) := by
  by_cases hq : q.2 ∈ I q.1
  · rw [tile_eq I q hq]
    exact (segment_measurable _).prod (segment_measurable _)
  · rw [tile_empty I q hq]
    exact MeasurableSet.empty

private theorem tile_disjoint (I : Fin m → Set (Fin m)) :
    Pairwise (onFun Disjoint (tile I)) := by
  intro q s h
  exact disjoint_left.mpr fun _ hq hs =>
    h (Prod.ext (same_segment hq.1 hs.1) (same_segment hq.2.1 hs.2.1))

private theorem matrix_sheet [NeZero m] (I : Fin m → Set (Fin m)) :
    sheet (strip {j | 0 < volume.real (strip (I j))}) (scan (fun j => strip (I j))) =
      ((volume : Measure ℝ).prod volume).restrict (⋃ q, tile I q) := by
  rw [sheet, Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict
    (scan_graph (fun j => strip_measurable (I j)))]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, _⟩
    obtain ⟨j, hy, hj⟩ := scan_mem.mp hz
    obtain ⟨t, ht, hx⟩ := mem_strip.mp hj
    exact mem_iUnion.mpr ⟨(j,t), hy, hx, ht⟩
  · intro hz
    obtain ⟨⟨j,t⟩, hy, hx, ht⟩ := mem_iUnion.mp hz
    exact ⟨scan_mem.mpr ⟨j, hy, mem_strip.mpr ⟨t, ht, hx⟩⟩,
      mem_strip.mpr ⟨j, row_pos ht, hy⟩, mem_univ _⟩

theorem area_matrix [NeZero m] (r : ℝ) (I : Fin m → Set (Fin m)) :
    area r (strip {j | 0 < volume.real (strip (I j))}) (scan (fun j => strip (I j))) =
      (1/(m:ℝ))^2 * ∑ j, ∑ t, (I j).indicator (tablePrice r I j) t := by
  let U := strip {j | 0 < volume.real (strip (I j))}
  let J := scan (fun j => strip (I j))
  let F := fun z : ℝ × ℝ => midRowPrice r
    (Real.log (correctedLengthAt 0.173 (transverse U J z.2) / correctedLengthAt 0.173 (J z.1)))
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have he (q : Fin m × Fin m) : EqOn F (fun _ => tablePrice r I q.1 q.2) (tile I q) := by
    intro z hz
    dsimp only [F, U, J, tablePrice]
    rw [matrix_column I hz.2.1, scan_eq _ hz.1]
  have hi (q : Fin m × Fin m) : IntegrableOn F (tile I q) μ := by
    have hfin : μ (tile I q) ≠ ⊤ := by
      by_cases hq : q.2 ∈ I q.1
      · rw [tile_eq I q hq, Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
      · simp [tile_empty I q hq]
    exact (integrableOn_const hfin).congr_fun (he q).symm (tile_measurable I q)
  change (∫ z, F z ∂sheet U J) = _
  rw [matrix_sheet I, integral_iUnion_fintype (tile_measurable I) (tile_disjoint I) hi,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [setIntegral_congr_fun (tile_measurable I (j,t)) (he (j,t))]
  by_cases ht : t ∈ I j
  · rw [tile_eq I (j,t) ht, setIntegral_const, smul_eq_mul, measureReal_prod_prod,
      segment_length, segment_length, indicator_of_mem ht, sq]
  · rw [tile_empty I (j,t) ht, setIntegral_empty, indicator_of_notMem ht, mul_zero]

end JointEntropy.Grid

