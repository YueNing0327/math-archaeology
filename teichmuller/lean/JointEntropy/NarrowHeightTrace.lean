import JointEntropy.NarrowDefs
import JointEntropy.TransferScan
import JointEntropy.FirstHeight

/-! Grid traces for the displacement d = 1/6. The row outside the open
segments (in particular at each endpoint) is empty. All integrals use the
original line length; only one factor of the bad width enters gridT2. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Narrow

variable {d m : ℕ} {D : Set (Cell d m)} {I : Cell d m → Set ℝ}

private theorem scan_outside {y : ℝ} (h : ¬ ∃ i : Fin m, y ∈ segment i)
    (J : Fin m → Set ℝ) : scan J y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi, _⟩ := scan_mem.mp hx
  exact h ⟨i, hi⟩

theorem trace_finite (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :
    (Set.range (traceRows I k x)).Finite := by
  refine ((Set.finite_range I).insert ∅).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases h : ∃ i : Fin m, y ∈ segment i
  · obtain ⟨i, hi⟩ := h
    rw [traceRows, scan_eq _ hi]
    exact mem_insert_of_mem _ (mem_range_self _)
  · rw [traceRows, scan_outside h]
    exact mem_insert _ _

theorem scan_first (I : Fin m → Set ℝ) :
    firstRows (scan I) = scan (fun i => Ioo 0 (firstHeight (I i))) := by
  funext y
  by_cases h : ∃ i : Fin m, y ∈ segment i
  · obtain ⟨i, hi⟩ := h
    rw [firstRows, scan_eq I hi, scan_eq _ hi]
  · rw [firstRows, scan_outside h, firstHeight_empty, Ioo_self, scan_outside h]

theorem trace_firstRows (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :
    firstRows (traceRows I k x) = traceRows (subgraph (firstHt I)) k x :=
  scan_first (fun i => I (update x k i))

/-- Summing over the redundant coordinate cancels the physical length 1/m. -/
theorem scan_volume [NeZero m] (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :
    (∑ x, ∫ y in strip (line D k x), height (1/6) (traceRows I k x y)) =
      blockVolume D (secondHt I) := by
  have h (x : Cell d m) :
      (∫ y in strip (line D k x), height (1/6) (traceRows I k x y)) =
      (1/(m:ℝ)) * ∑ i, D.indicator (secondHt I) (update x k i) := by
    rw [traceRows, scan_integral]
    simp only [indicator_apply, line, mem_ofPred_eq, secondHt]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_update k, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul]
  rfl

theorem trace_level (h : badBase I ⊆ D) (k : Fin d) (x : Cell d m)
    {t : ℝ} (ht : 0 ≤ t) :
    level (volume.restrict (strip (line D k x)))
      (fun y => height (1/6) (traceRows I k x y)) t =
      frac (line (onTop (badBase I) (secondHt I) t) k x) := by
  have he {i : Fin m} {y : ℝ} (hy : y ∈ segment i) :
      height (1/6) (traceRows I k x y) = secondHt I (update x k i) :=
    congrArg (height (1/6)) (scan_eq (fun j => I (update x k j)) hy)
  rw [level, measureReal_restrict_apply' (strip_measurable _), ← strip_volume]
  congr 1
  ext y
  rw [mem_inter_iff, mem_ofPred_eq, mem_strip, mem_strip]
  constructor
  · rintro ⟨hy, i, _, hi⟩
    rw [he hi] at hy
    exact ⟨i, ⟨ht.trans_lt hy, hy⟩, hi⟩
  · rintro ⟨i, hi, hy⟩
    exact ⟨(he hy).symm ▸ hi.2, i, h hi.1, hy⟩

theorem trace_bad (h : badBase I ⊆ D) (k : Fin d) (x : Cell d m) :
    badWidth (strip (line D k x)) (traceRows I k x) = frac (line (badBase I) k x) := by
  have he : onTop (badBase I) (secondHt I) 0 = badBase I := by
    ext y
    simp only [onTop, badBase, mem_ofPred_eq, and_self]
  have h₀ := trace_level h k x (le_refl 0)
  rwa [he] at h₀

private theorem length_times_factor (p b u : ℝ) :
    u * heightFactor p (u / b) = b * kernel p (u / b) := by
  by_cases hb : b = 0
  · simp [hb, heightFactor]
  by_cases hu : u = 0
  · simp [hu, kernel]
  unfold heightFactor kernel
  field_simp

theorem trace_T2 {p : ℝ} (_hp : 1 < p) (h : badBase I ⊆ D) (k : Fin d) (x : Cell d m) :
    rawT2 (frac (line (badBase I) k x)) p (volume.restrict (strip (line D k x)))
        (fun y => height (1/6) (traceRows I k x y)) =
      gridT2 p (badBase I) (secondHt I) k x := by
  unfold rawT2 gridT2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [levelBill]
  rw [trace_level h k x (mem_Ioi.mp ht).le]
  exact length_times_factor _ _ _

end JointEntropy.Grid.Narrow
end
