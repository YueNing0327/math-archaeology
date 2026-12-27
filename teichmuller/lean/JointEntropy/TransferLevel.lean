import JointEntropy.TransferDefs
import JointEntropy.TransferScan

/-! Physical widths of the second-layer sections. The row law along a
grid line is the restriction of volume, not a conditional probability.
No nonempty-line hypothesis is needed. -/

noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d m : ℕ} {D : Set (Cell d m)} {I : Cell d m → Set ℝ}

/-- On the original base the strict height level is exactly a union of
the open cells of the grid. This also holds at a tied height. -/
theorem trace_level (h : badBase I ⊆ D) (k : Fin d) (x : Cell d m)
    {t : ℝ} (ht : 0 ≤ t) :
    level (volume.restrict (strip (line D k x)))
      (fun y => height 0.173 (traceRows I k x y)) t =
      frac (line (onTop (badBase I) (secondHt I) t) k x) := by
  have he {i : Fin m} {y : ℝ} (hy : y ∈ segment i) :
      height 0.173 (traceRows I k x y) = secondHt I (update x k i) :=
    congrArg (height 0.173) (scan_eq (fun j => I (update x k j)) hy)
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

/-- The equality of the two integrands is algebraic. At zero width the
two sides vanish by definition; at an empty level the kernel vanishes. -/
private theorem length_times_factor (p b u : ℝ) :
    u * heightFactor p (u / b) = b * kernel p (u / b) := by
  by_cases hb : b = 0
  · simp [hb, heightFactor]
  by_cases hu : u = 0
  · simp [hu, kernel]
  unfold heightFactor kernel
  field_simp

/-- The one original bad width b multiplies the kernel, exactly as in
the continuous level formula. The identity itself does not use p>1. -/
theorem trace_T2 {p : ℝ} (_hp : 1 < p) (h : badBase I ⊆ D) (k : Fin d) (x : Cell d m) :
    rawT2 (frac (line (badBase I) k x)) p (volume.restrict (strip (line D k x)))
        (fun y => height 0.173 (traceRows I k x y)) =
      gridT2 p (badBase I) (secondHt I) k x := by
  unfold rawT2 gridT2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [levelBill]
  rw [trace_level h k x (mem_Ioi.mp ht).le]
  exact length_times_factor _ _ _

end JointEntropy.Grid
end
