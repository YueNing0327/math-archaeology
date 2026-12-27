import JointEntropy.RampBoxDerivativeCont


/-! Public indicator lemmas for the moving cells used in root differentiation. -/

open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ}



theorem box_indicator_stable (x : Cell d m) (t : ℝ) :
    ∀ᵐ y : Pt d, ∀ᶠ s in 𝓝 t, y ∈ productBox x s ↔ y ∈ productBox x t :=
  ae_clip_stable x t

theorem box_indicator_meas (x : Cell d m) (t : ℝ) : MeasurableSet (productBox x t) :=
  measurable_clip x t

theorem box_indicator_sub (x : Cell d m) (t : ℝ) : productBox x t ⊆ unit d :=
  fun _ hy i hi ↦ segment_sub (x i) (hy i hi).1

end JointEntropy.Grid.Ramp
