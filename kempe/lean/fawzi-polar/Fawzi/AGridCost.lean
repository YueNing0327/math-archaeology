import Fawzi.APencilDefs

noncomputable section
namespace Fawzi.A
open Matrix

/-- The trace cost with the optional extra square. -/
def gridCost {a : ℕ} (c : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) : ℝ :=
  Y.trace / 2 + c * (gridLast Y.toBlocks₁₁.toBlocks₁₂)^2

end Fawzi.A
