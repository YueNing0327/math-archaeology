import JointEntropy.TenPrice
import JointEntropy.TransferDefs

/-! Only quantities depending on the ten-dimensional price change;
the grid, both physical heights, and the kernel projection are shared. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Dec

variable {d m : ℕ}

def area (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, Ten.price r (Real.log (correctedLengthAt 0.173 (transverse U I z.2) /
    correctedLengthAt 0.173 (I z.1))) ∂sheet U I

def lateral (r : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :=
  ∑ x, area r (strip (line D k x)) (traceRows I k x)

def FirstProjection (d m : ℕ) (r p : ℝ) : Prop :=
  ∀ c : Pt d, 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Cell d m → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, x ∈ D ↔ 0 < f x) →
    gMean p c * blockVolume D f + (∑ k, (qMean p c k * projMass D k -
      qHat p c k * (projMass D k - lateral r D (subgraph f) k))) ≤ graphPay p c D f

def billOne (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Cell d m → ℝ) (r : ℝ) :=
  gMean p c * blockVolume D f +
    ∑ k, (qMean p c k * projMass D k - qHat p c k * (projMass D k - lateral r D (subgraph f) k))

end JointEntropy.Grid.Dec
