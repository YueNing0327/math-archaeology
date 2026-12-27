import JointEntropy.KernelDefs
import JointEntropy.GridShares
import JointEntropy.GridLoss
import JointEntropy.GridMean

/-! The layer integral with physical height t. Neither the uniform
variables nor the endpoint scale depend on the cut. Self-coefficient 1. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

def coeff (p : ℝ) (c u : Pt d) (k : Fin d) :=
  c k * |u k|^p / powerSum p c u

def shade (p Z r : ℝ) := 1 - disc p (Z*r^p)

def tax (p : ℝ) (c : Pt d) (k : Fin d) (r : ℝ) :=
  ∫ u in unit d, coeff p c u k * shade p (powerSum p c u) r

def layerLoss (p : ℝ) (c : Pt d) (t : ℝ) (y : Pt d) :=
  shade p (powerSum p c y) (1/t)

def rootCost (p : ℝ) (c : Pt d) (v : ℝ) (y : Pt d) :=
  (v^p + powerSum p c y)^(1/p)

def baseTax (p : ℝ) (c : Pt d) (k : Fin d) (b t : ℝ) :=
  b * tax p c k (min 1 (b/t))

def pool (E : Set (Cell d m)) (v : Cell d m → ℝ) (t : ℝ) :=
  {x | x ∈ E ∧ v x ≤ t}

def onTop (E : Set (Cell d m)) (v : Cell d m → ℝ) (t : ℝ) :=
  {x | x ∈ E ∧ t < v x}

def levelBill (p : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) (t : ℝ) :=
  let b := frac (line E k x)
  b * kernel p (frac (line (onTop E v t) k x)/b)

def gridT2 (p : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :=
  ∫ t in Ioi (0:ℝ), levelBill p E v k x t

def blockVolume (E : Set (Cell d m)) (v : Cell d m → ℝ) := weightSum v E
def projMass (E : Set (Cell d m)) (k : Fin d) :=
  ∑ x, frac (line E k x)^2

def graphPay (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  weightSum (fun x => avg x (rootCost p c (v x))) E

end JointEntropy.Grid

