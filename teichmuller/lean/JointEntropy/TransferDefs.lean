import JointEntropy.CompFinish
import JointEntropy.KernelProjection
import JointEntropy.CutFinish

/-! Plane and row terms in physical units. No translation of the
occupied base, and no change of the physical first height. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

def dilation (a : ℝ) (A : Set ℝ) := {x | x/a ∈ A}
def resize (a : ℝ) (I : ℝ → Set ℝ) (y : ℝ) := dilation a (I (y/a))
def area (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, midRowPrice r (Real.log (correctedLengthAt 0.173 (transverse U I z.2) /
    correctedLengthAt 0.173 (I z.1))) ∂sheet U I

def badWidth (U : Set ℝ) (I : ℝ → Set ℝ) :=
  (volume.restrict U).real {y | 0 < height 0.173 (I y)}

def scan (I : Fin m → Set ℝ) (y : ℝ) : Set ℝ := ⋃ i, ⋃ (_ : y ∈ segment i), I i
def traceRows (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :=
  scan (fun i => I (update x k i))

def lateral (r : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :=
  ∑ x, area r (strip (line D k x)) (traceRows I k x)

def rowLength (I : Cell d m → Set ℝ) (x : Cell d m) := volume.real (I x)
def secondHt (I : Cell d m → Set ℝ) (x : Cell d m) := height 0.173 (I x)
def firstHt (I : Cell d m → Set ℝ) (x : Cell d m) := firstHeightAt 0.173 (I x)
def badBase (I : Cell d m → Set ℝ) := {x | 0 < secondHt I x}
def subgraph (v : Cell d m → ℝ) (x : Cell d m) := Ioo 0 (v x)

def widthCharge (p : ℝ) (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) :=
  ∑ x, gridT2 p E v k x

def FirstProjection (d m : ℕ) (r p : ℝ) : Prop :=
  ∀ c : Pt d, 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Cell d m → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, x ∈ D ↔ 0 < f x) →
    gMean p c * blockVolume D f + (∑ k, (qMean p c k * projMass D k -
      qHat p c k * (projMass D k - lateral r D (subgraph f) k))) ≤ graphPay p c D f

def zoom (p : ℝ) (c : Pt d) (a : ℝ) : Pt d := fun j => c j / a^p
def zeroMarginal (p : ℝ) (c : Pt d) (j : Fin d) :=
  ∫ u in unit d, coeff p c u j * (powerSum p c u)^(1/p)

def projected (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (v : Cell d m → ℝ) :=
  gMean p c * blockVolume D v +
    ∑ k, (qMean p c k * projMass D k - qHat p c k * widthCharge p D v k)

def billOne (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Cell d m → ℝ) (r : ℝ) :=
  gMean p c * blockVolume D f +
    ∑ k, (qMean p c k * projMass D k - qHat p c k * (projMass D k - lateral r D (subgraph f) k))

def billTwo (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  0.52*(0.818*11.48)*projected p (zoom p c (0.818*11.48)) E (fun x => v x/0.818) +
  0.48*(∑ k, zeroMarginal p c k * projMass E k)

def payTwo (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  0.52*graphPay p c E (fun x => 11.48*v x) + 0.48*graphPay p c E (fun _ => 0)

end JointEntropy.Grid

