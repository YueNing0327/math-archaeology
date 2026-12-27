import JointEntropy.AngularDefs

/-! Unit reference box, logarithmic deformations and the actual marginal
matrix. No balancing is built into the class of coefficient tables. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ}

def scaledTable (a : Table n) (p : ℝ) (s : Point n) : Table n :=
  fun i j => a i j * (s j / s i)^p

def edgeValue (a : Table n) (p : ℝ) (i j : Fin n) (x : Point n) :=
  a i j * |x j|^p * (weight a p i x)^(1-p)

def rowMean (a : Table n) (p : ℝ) (i : Fin n) :=
  faceAvg (-1) 1 i 1 (weight a p i)

def edgeMean (a : Table n) (p : ℝ) (i j : Fin n) :=
  faceAvg (-1) 1 i 1 (edgeValue a p i j)

def marginal (a : Table n) (p : ℝ) (i j : Fin n) :=
  if j = i then 0 else edgeMean a p i j

def InBalance (a : Table n) (p : ℝ) :=
  ∀ i, (∑ j, marginal a p i j) = ∑ j, marginal a p j i

def logPath (d : Point n) (t : ℝ) : Point n :=
  fun j => Real.exp (t * d j)

def logRow (a : Table n) (p : ℝ) (i : Fin n) (d x : Point n) (t : ℝ) :=
  weight a p i (fun j => Real.exp (t * (d j - d i)) * x j)

def logSlope (a : Table n) (p : ℝ) (i : Fin n) (d x : Point n) :=
  ∑ j, edgeValue a p i j x * (d j - d i)

/-- Smooth cuts on the positive oriented faces of the unit reference cube.
Tangential coordinates still range over the full signed cube. -/
def UnitFaces (a : Table n) (p C : ℝ) : Prop :=
  ∀ u : Point n → ℝ, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
  ∀ k : Fin n, (∫⁻ x, ENNReal.ofReal (C*u x) ∂boxFace (-1) 1 k 1) ≤
    ∫⁻ x, ∑ i, ENNReal.ofReal (faceTerm a p 1 u k 1 i x) ∂boxFace (-1) 1 k 1

end Teichmuller
