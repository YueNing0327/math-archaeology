import JointEntropy.TransferDefs

/-! Physical scan of a labelled line. The open grid intervals have length
1/m. Their omitted endpoints carry empty rows, so pointwise identities for
the first layer do not require a change of representative. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

theorem scan_mem {I : Fin m → Set ℝ} {y x : ℝ} :
    x ∈ scan I y ↔ ∃ i, y ∈ segment i ∧ x ∈ I i := by
  simp [scan]

theorem scan_eq (I : Fin m → Set ℝ) {y : ℝ} {i : Fin m} (hy : y ∈ segment i) :
    scan I y = I i := by
  ext x
  rw [scan_mem]
  refine ⟨?_, fun hx => ⟨i, hy, hx⟩⟩
  rintro ⟨j, hj, hx⟩
  have h : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (segment_disjoint hne) hj hy
  exact h ▸ hx

theorem scan_graph {I : Fin m → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ scan I z.1} := by
  have he : {z : ℝ × ℝ | z.2 ∈ scan I z.1} = ⋃ i, segment i ×ˢ I i := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, scan_mem]
  rw [he]
  exact MeasurableSet.iUnion fun i => (segment_measurable i).prod (hI i)

theorem scan_sub {I : Fin m → Set ℝ} (hs : ∀ i, I i ⊆ Ioo 0 1) (y : ℝ) :
    scan I y ⊆ Ioo 0 1 := by
  intro x hx
  obtain ⟨i, _, hi⟩ := scan_mem.mp hx
  exact hs i hi

theorem scan_first (I : Fin m → Set ℝ) :
    firstRowsAt 0.173 (scan I) = scan (fun i => Ioo 0 (firstHeightAt 0.173 (I i))) := by
  funext y
  by_cases h : ∃ i : Fin m, y ∈ segment i
  · obtain ⟨i, hi⟩ := h
    rw [firstRowsAt, scan_eq I hi, scan_eq _ hi]
  · have he (J : Fin m → Set ℝ) : scan J y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi, _⟩ := scan_mem.mp hx
      exact h ⟨i, hi⟩
    rw [firstRowsAt, he, firstHeightAt_empty (by norm_num), Ioo_self, he]

private theorem scan_segment_integrable (I : Fin m → Set ℝ) (i : Fin m) (f : Set ℝ → ℝ) :
    IntegrableOn (fun y => f (scan I y)) (segment i) := by
  refine (integrableOn_const (C := f (I i)) measure_Ioo_lt_top.ne).congr_fun ?_
    (segment_measurable i)
  exact fun _ hy => congrArg f (scan_eq I hy).symm

theorem scan_integrable (I : Fin m → Set ℝ) (A : Set (Fin m)) (f : Set ℝ → ℝ) :
    IntegrableOn (fun y => f (scan I y)) (strip A) := by
  rw [strip, integrableOn_finite_biUnion A.toFinite]
  exact fun i _ => scan_segment_integrable I i f

theorem scan_integral (I : Fin m → Set ℝ) (A : Set (Fin m)) (f : Set ℝ → ℝ) :
    (∫ y in strip A, f (scan I y)) = (1/(m:ℝ)) * ∑ i, A.indicator (fun j => f (I j)) i := by
  have hs : (∑ i, A.indicator (fun j => f (I j)) i) = ∑ i ∈ A.toFinset, f (I i) := by
    simpa only [Set.coe_toFinset] using Finset.sum_indicator_subset
      (fun j => f (I j)) (Finset.subset_univ A.toFinset)
  have he : strip A = ⋃ i ∈ A.toFinset, segment i := by simp [strip]
  rw [hs, Finset.mul_sum, he, integral_biUnion_finset _ (fun i _ => segment_measurable i)
    (fun _ _ _ _ h => segment_disjoint h) (fun i _ => scan_segment_integrable I i f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (∫ y in segment i, f (scan I y)) = ∫ _ in segment i, f (I i) from
    setIntegral_congr_fun (segment_measurable i) fun _ hy => congrArg f (scan_eq I hy),
    setIntegral_const, segment_length, smul_eq_mul]

/-- The factor 1/m above cancels the m choices of the redundant k coordinate.
No other normalization of the layer heights is made. -/
theorem scan_volume [NeZero m] (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :
    (∑ x, ∫ y in strip (line D k x), height 0.173 (traceRows I k x y)) =
      blockVolume D (secondHt I) := by
  have h (x : Cell d m) :
      (∫ y in strip (line D k x), height 0.173 (traceRows I k x y)) =
      (1/(m:ℝ)) * ∑ i, D.indicator (secondHt I) (update x k i) := by
    rw [traceRows, scan_integral]
    simp only [indicator_apply, line, mem_ofPred_eq, secondHt]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_update k, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul]
  rfl

end JointEntropy.Grid
