import JointEntropy.RampBoxDerivativeAxis
import JointEntropy.RampBoxDerivativeCont
import JointEntropy.RampBoxDerivativeCone

/-! The moving-box derivative in the first-layer ramp. Disintegration by
the largest coordinate leaves a finite sum of ordinary primitives. -/

open MeasureTheory Set Function
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {i : Fin m} {t : ℝ}

theorem box_slice_continuous (x : Cell (d+1) m) (k : Fin (d+1))
    {g : Pt (d+1) → ℝ} (hg : Continuous g) :
    Continuous (fun r : ℝ => ∫ u in productBox (fun j => x (k.succAbove j)) r,
      g (k.insertNth r u)) := by
  have hc : Continuous (fun z : ℝ × Pt d => (k.insertNth z.1 z.2 : Pt (d+1))) := by
    apply continuous_pi
    rw [Fin.forall_iff_succAbove k]
    constructor
    · simp only [Fin.insertNth_apply_same]
      exact continuous_fst
    · intro j
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp continuous_snd
  exact box_param_continuous _ (g := fun r u => g (k.insertNth r u)) (hg.comp hc)

/-- Every coordinate currently clipped in the interior contributes one
upper face. The result also covers simultaneous motion of several faces. -/
theorem box_deriv (x : Cell (d+1) m) (h : t ∈ segment i)
    {g : Pt (d+1) → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => ∫ y in productBox x s, g y)
      (∑ k : Fin (d+1), if x k = i then
        ∫ u in productBox (fun j => x (k.succAbove j)) t,
          g (k.insertNth t u)
        else 0) t := by
  have hk (k : Fin (d+1)) (_ : k ∈ Finset.univ) :=
    span_integral_deriv (x k) h (box_slice_continuous x k hg)
  exact (HasDerivAt.fun_sum hk).congr_of_eventuallyEq
    (.of_forall fun s => box_slice_integral x s hg)

end JointEntropy.Grid.Ramp
