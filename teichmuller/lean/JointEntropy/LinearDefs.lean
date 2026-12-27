import JointEntropy.Problem
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ}

/-- Length of the open superlevel section in axis i. -/
def widthAt (u : Point n → ℝ) (i : Fin n) (t : ℝ) (x : Point n) : ℝ :=
  volume.real {r : ℝ | t < u (update x i r)}

def openWidth (S : Set (Point n)) (i : Fin n) (x : Point n) : ℝ :=
  volume.real {r : ℝ | update x i r ∈ S}

def linearBox (a : Table n) (s : Point n) : ℝ :=
  ∑ i, ∑ j, a i j * (if i = j then 1 else s j / (2 * s i))

def chargeAt (u : Point n → ℝ) (i j : Fin n) (t : ℝ) (x : Point n) : ℝ≥0∞ :=
  if t < u x then ENNReal.ofReal (if i = j then 1 else widthAt u j t x / (2 * widthAt u i t x))
  else 0

def projectedAt (u : Point n → ℝ) (i j : Fin n) (t : ℝ) (x : Point n) : ℝ≥0∞ :=
  if t < u x then ENNReal.ofReal (2 * |x j| / widthAt u i t x) else 0

end Teichmuller
