import JointEntropy.GridNormalDefs
import JointEntropy.GridBox

noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid
variable {d : ℕ}

def fiber (S : Set (Pt d)) (k : Fin d) (x : Pt d) : Set ℝ :=
  {t | update x k t ∈ S}

def unitCost (B : ℝ → ℝ) (A : Set ℝ) :=
  let u := midVerticalCost A
  u + B u

def sectionPrice (B : ℝ → ℝ) (A : Set ℝ) := volume.real A * unitCost B A

def invoice (B : ℝ → ℝ) (S : Set (Pt d)) (k : Fin d) :=
  ∫ x in unit d, sectionPrice B (fiber S k x)

/-- The normal test, including the coefficient that must be kept
throughout the induction on merged rows. -/
def NormalTest (p : ℝ) (c : Pt d) (B : ℝ → ℝ) : Prop :=
  ∀ S : Set (Pt d), MeasurableSet S → S ⊆ unit d →
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * ∫ x in S, unitCost B (fiber S k x)

end JointEntropy.Grid

