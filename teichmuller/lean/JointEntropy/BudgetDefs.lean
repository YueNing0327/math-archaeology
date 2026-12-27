import JointEntropy.Core
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Scalar functions shared by the large-height estimates. F = 1 + M.
At zero psi and cutPsi have value one. -/
noncomputable section
namespace JointEntropy

def psi (x : ℝ) := 1 - x + x * Real.log x

/-- The positive-side price A_M, extended by zero to the negative half-line. -/
def positivePrice (F u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ Real.log F then Real.exp u - 1 - u
  else F - 1 - Real.log F + (F - 1) * (u - Real.log F)

def cutPsi (F x : ℝ) := psi x - x * positivePrice F (-Real.log x)

def refund (F a e : ℝ) := e / F * (1 - e / (2 * F * a))

/-- Seven-next §3: deliberately excludes the global entropy and Db² terms. -/
def rowTerm (F h s l v : ℝ) :=
  psi l - l * positivePrice F (2 * Real.log 2 * v / l - Real.log l) -
    F * h * cutPsi F (l-v) + (s - 2 * Real.log 2) * v

/-- Amount needed in (4), before subtraction of J. -/
def demand (F a q : ℝ) := F * (1+a) * Real.log ((1+a) / (a+q))

end JointEntropy
