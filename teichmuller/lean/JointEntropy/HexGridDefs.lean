import JointEntropy.HexDefs

noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Six
variable {d m : ℕ}

def unitCost (A : Set ℝ) := Hex.verticalCost A + sixNegative (Hex.verticalCost A)
def invoice (S : Set (Pt d)) (k : Fin d) :=
  ∫ x in unit d, volume.real (fiber S k x) * unitCost (fiber S k x)
def NormalTest (p : ℝ) (c : Pt d) : Prop :=
  ∀ S : Set (Pt d), MeasurableSet S → S ⊆ unit d →
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * ∫ x in S, unitCost (fiber S k x)

end JointEntropy.Grid.Six
