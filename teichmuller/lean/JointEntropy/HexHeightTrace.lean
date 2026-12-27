import JointEntropy.HexGridTest
import JointEntropy.TransferScan
import JointEntropy.NarrowHeightTrace

/-! Grid traces for the displacement d = 0.157. The row outside the open
segments (in particular at each endpoint) is empty. All integrals use the
original line length, with no rescaling of the heights. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Six

variable {d m : ℕ} {D : Set (Cell d m)} {I : Cell d m → Set ℝ}

private theorem scan_outside {y : ℝ} (h : ¬ ∃ i : Fin m, y ∈ segment i)
    (J : Fin m → Set ℝ) : scan J y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi, _⟩ := scan_mem.mp hx
  exact h ⟨i, hi⟩

theorem trace_finite (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :
    (Set.range (traceRows I k x)).Finite := Narrow.trace_finite I k x

private theorem empty_first : firstHeightAt 0.157 ∅ = 0 := by
  have ha := Hex.height_bounds ∅
  have he : height 0.157 ∅ = 0 := le_antisymm (by simpa using ha.2) ha.1
  simp [firstHeightAt, he]

theorem scan_first (I : Fin m → Set ℝ) :
    firstRowsAt 0.157 (scan I) = scan (fun i => Ioo 0 (firstHeightAt 0.157 (I i))) := by
  funext y
  by_cases h : ∃ i : Fin m, y ∈ segment i
  · obtain ⟨i, hi⟩ := h
    rw [firstRowsAt, scan_eq I hi, scan_eq _ hi]
  · rw [firstRowsAt, scan_outside h, empty_first, Ioo_self, scan_outside h]

theorem trace_firstRows (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :
    firstRowsAt 0.157 (traceRows I k x) = traceRows (subgraph (firstHt I)) k x :=
  scan_first (fun i => I (update x k i))

/-- Summing over the redundant coordinate cancels the physical length 1/m. -/
theorem scan_volume [NeZero m] (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :
    (∑ x, ∫ y in strip (line D k x), height 0.157 (traceRows I k x y)) =
      blockVolume D (secondHt I) := by
  have h (x : Cell d m) :
      (∫ y in strip (line D k x), height 0.157 (traceRows I k x y)) =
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
      (fun y => height 0.157 (traceRows I k x y)) t =
      frac (line (onTop (badBase I) (secondHt I) t) k x) := by
  have he {i : Fin m} {y : ℝ} (hy : y ∈ segment i) :
      height 0.157 (traceRows I k x y) = secondHt I (update x k i) :=
    congrArg (height 0.157) (scan_eq (fun j => I (update x k j)) hy)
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

/-- Integrate the strict upper levels on this line only, not on a
probability space normalized by the line width. -/
theorem trace_depth (h : Six.badBase I ⊆ D) (k : Fin d) (x : Cell d m) :
    (∫ y in strip (line D k x), height 0.157 (traceRows I k x y)) =
      Adaptive.depth (Six.badBase I) (Six.secondHt I) k x := by
  have hi : Integrable (fun y => height 0.157 (traceRows I k x y))
      (volume.restrict (strip (line D k x))) :=
    scan_integrable (fun i => I (update x k i)) (line D k x) (height 0.157)
  have hn (y : ℝ) : 0 ≤ height 0.157 (traceRows I k x y) :=
    (Hex.height_bounds _).1
  rw [hi.integral_eq_integral_meas_lt (.of_forall hn), Adaptive.depth]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    Six.trace_level h k x (mem_Ioi.mp ht).le

end JointEntropy.Grid.Six
end
