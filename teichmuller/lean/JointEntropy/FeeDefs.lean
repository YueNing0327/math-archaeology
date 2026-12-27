import JointEntropy.FirstDefs

noncomputable section
namespace JointEntropy
open MeasureTheory Set

def pairFee (A B : Set ℝ) : ℝ :=
  Real.log 2 * volume.real (A \ B) + (1/6:ℝ) * volume.real (B \ A)

def slice (I : ℝ → Set ℝ) (x : ℝ) := {y | x ∈ I y}

def cutFamily (R : ℝ) (s : ℝ → ℝ) (y : ℝ) :=
  {x | x ∈ Ioo 0 R ∧ y ∈ Ioo 0 (s x)}

end JointEntropy
