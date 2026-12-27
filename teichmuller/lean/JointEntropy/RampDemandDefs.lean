import JointEntropy.RampDefs

/-! The old tangent directions evaluated on one entering face, and the
total right rate of the demand when all coordinate walls move together. -/
noncomputable section
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ}

def sliced (p r : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ j : Fin d, axes j t (fun x => net p r c (k.succAbove j) (strand f j x) t)

def drate (p r : ℝ) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ) (i : Fin m) (t : ℝ) :=
  (∑ k, (2*qMean p c k*(t*totalArea (active (onFace f k i) 0) t) +
    sliced p r c k (onFace f k i) t)) -
    ∑ k, qHat p c k*dues r (active f t) k t

end JointEntropy.Grid.Ramp
