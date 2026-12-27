import JointEntropy.RampDefs

/-! The increment on the new coordinate wall of the clipped physical cube. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ}

def onWall (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (f : Cell d m → ℝ) (t : ℝ) :=
  weightSum (fun x => ∫ u in productBox x t,
    rootCost p c (min (f x) t) (k.insertNth t u)) (active f 0)

end JointEntropy.Grid.Ramp

