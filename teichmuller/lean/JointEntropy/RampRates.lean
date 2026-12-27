import JointEntropy.RampJet

/-! Rates in the plane perpendicular to the remaining axes.
The incoming column and each old one share the same current stack. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Ramp
variable {m : ℕ}

def entry (f : Fin m → ℝ) (i : Fin m) (h t : ℝ) :=
  if h ≤ f i then t / min (f i) t +
    ∑ j ∈ (stack f h).toFinset, width j t / min (f j) t else 0

def lowering (f : Fin m → ℝ) (h t : ℝ) :=
  ∑ j ∈ (stack f h).toFinset, if t < f j then width j t / t else 0

def starts (f : Fin m → ℝ) (h t : ℝ) : ℝ := if t ∈ Ioc (floorAt f h) h then 1 else 0

def speed (r : ℝ) (f : Fin m → ℝ) (i : Fin m) (h t : ℝ) :=
  starts f h t * band r f h t + thick f h t * (entry f i h t - lowering f h t)

def planeRate (r : ℝ) (f : Fin m → ℝ) (i : Fin m) (t : ℝ) :=
  (if 0 < f i then 2*t else 0) - invoiceLine r (high f t) t

end JointEntropy.Grid.Ramp
