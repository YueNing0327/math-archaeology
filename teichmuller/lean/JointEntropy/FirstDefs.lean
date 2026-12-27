import JointEntropy.Corrected

/-! First-layer projection, and the piecewise linear kernels of
limit-closure/alternate.md §2.2. -/
noncomputable section
namespace JointEntropy
open MeasureTheory Set

def tent (t u : ℝ) := min t u - t*u

def firstHeight (A : Set ℝ) := volume.real A - height (1/6) A

def firstRows {Y : Type*} (I : Y → Set ℝ) (y : Y) : Set ℝ := Ioo 0 (firstHeight (I y))

def fee (A : Set ℝ) := 2 * Real.log 2 * height (1/6) A

end JointEntropy
