import JointEntropy.NarrowInvoiceLengths

/-! Evaluate the horizontal sheet on its actual disjoint rectangles, then
regroup its invoices by the original occupied cells. The normal and lateral
terms use the same vector of corrected lengths, throughout at d = 1/6. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Narrow
open JointEntropy.Low (Tariff)
variable {d m : ℕ}

def tablePrice (P : Tariff) (I : Fin m → Set (Fin m)) (j t : Fin m) :=
  Low.price P (Real.log (correctedLength (strip {s | t ∈ I s}) /
    correctedLength (strip (I j))))

def cellSide (P : Tariff) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell (d+1) m) :=
  Low.price P (Real.log (cellLength A x (i.succAbove j) / cellLength A x i))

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

theorem area_matrix [NeZero m] (P : Tariff) (I : Fin m → Set (Fin m)) :
    area P (strip {j | 0 < volume.real (strip (I j))}) (scan (fun j => strip (I j))) =
      (1/(m:ℝ))^2 * ∑ j, ∑ t, (I j).indicator (tablePrice P I j) t := by
  let U := strip {j | 0 < volume.real (strip (I j))}
  let J := scan (fun j => strip (I j))
  let F := fun z : ℝ × ℝ => Low.price P
    (Real.log (correctedLength (transverse U J z.2) / correctedLength (J z.1)))
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have he (q : Fin m × Fin m) : EqOn F (fun _ => tablePrice P I q.1 q.2) (tile I q) := by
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

/- Regroup the two-coordinate slab by occupied cells. -/
private theorem lateral_entry (P : Tariff) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) (x : Cell d m) (s t : Fin m) :
    (slices A i (update x j s)).indicator
      (tablePrice P (fun k => slices A i (update x j k)) s) t =
    A.indicator (cellSide P A i j) (i.insertNth t (update x j s)) := by
  simp only [indicator_apply, tablePrice, cellSide, cellLength, slices, line, mem_ofPred_eq,
    Fin.update_insertNth, ← Fin.insertNth_update, update_idem]

private theorem lateral_reindex (P : Tariff) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) :
    (∑ x : Cell d m, ∑ s : Fin m, ∑ t : Fin m, (slices A i (update x j s)).indicator
      (tablePrice P (fun k => slices A i (update x j k)) s) t) =
    (m:ℝ) * weightSum (cellSide P A i j) A := by
  let f := A.indicator (cellSide P A i j)
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  simp_rw [lateral_entry]
  rw [sum_update j (fun x => ∑ t : Fin m, f (i.insertNth t x)), weightSum, ← e.sum_comp f,
    Fintype.sum_prod_type]
  rfl

theorem lateral_cell [NeZero m] (P : Tariff) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (j : Fin d) :
    lateral P (foot A i) (tracks A i) j = 1/(m:ℝ) * weightSum (cellSide P A i j) A := by
  have hrow (x : Cell d m) :
      area P (strip (line (foot A i) j x)) (traceRows (tracks A i) j x) =
      (1/(m:ℝ))^2 * ∑ s : Fin m, ∑ t : Fin m, (slices A i (update x j s)).indicator
        (tablePrice P (fun k => slices A i (update x j k)) s) t :=
    area_matrix P (fun k => slices A i (update x j k))
  simp_rw [lateral, hrow]
  rw [← Finset.mul_sum, lateral_reindex, ← mul_assoc]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

/- The incoming normal uses the physical reciprocal corrected length. -/
variable (a : Table (d+2)) (p : ℝ) (P : Tariff) (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m))

theorem tangent_cell (x : Cell (d+1) m) :
    rowInvoice a p k P.F P.B (axis k i) (k.insertNth 1 (cellLength A x)) =
    edgeMean a p (axis k i) (axis k i) + 2*marginal a p (axis k i) k * (1/cellLength A x i) +
      ∑ j, marginal a p (axis k i) (side k i j) * cellSide P A i j x := by
  rw [rowInvoice, Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ i]
  have hz : marginal a p (axis k i) (k.succAbove i) = 0 := by simp [marginal, axis]
  rw [hz, zero_mul, zero_add]
  simp only [rowQuote, ite_true, ite_eq_right (k.succAbove_ne _), side, cellSide,
    Low.price, Fin.insertNth_apply_succAbove, axis]
  ring

theorem fullBill_eq [NeZero m] :
    (m:ℝ)^d * (∫ x in region A, rowInvoice a p k P.F P.B (axis k i)
        (lengths k (region A) x)) = fullBill a k i p P A := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h := lengths_integral A k (rowInvoice a p k P.F P.B (axis k i))
  rw [pow_succ, mul_right_comm, ← eq_div_iff hm.ne'] at h
  rw [h, fullBill, bill, cell_volume, cell_recess]
  simp only [lateral_cell, tangent_cell, weightSum_eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_one, mul_left_comm]
  ring

end JointEntropy.Grid.Narrow
