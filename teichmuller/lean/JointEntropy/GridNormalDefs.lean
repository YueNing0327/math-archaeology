import JointEntropy.GridMixDefs
import JointEntropy.FlowDefs

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid
variable {d : ℕ}

def gamma (p : ℝ) := 1 - 1/p
def powerSum (p : ℝ) (c x : Pt d) := ∑ k, c k * |x k|^p
def disc (p z : ℝ) := (1+z)^(-gamma p)
def loss (p : ℝ) (c x : Pt d) := 1-disc p (powerSum p c x)
def share (p : ℝ) (c x : Pt d) (k : Fin d) :=
  (c k * |x k|^p / powerSum p c x) * loss p c x
def qPart (p : ℝ) (c x : Pt d) (k : Fin d) :=
  c k * |x k|^p * disc p (powerSum p c x)
def qHat (p : ℝ) (c : Pt d) (k : Fin d) :=
  (∫ x in unit d, share p c x k) / gamma p
def qMean (p : ℝ) (c : Pt d) (k : Fin d) :=
  ∫ x in unit d, qPart p c x k
def gMean (p : ℝ) (c : Pt d) := ∫ x in unit d, disc p (powerSum p c x)

end JointEntropy.Grid

