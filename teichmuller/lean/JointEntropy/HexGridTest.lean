import JointEntropy.HexReserveDefs

noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Six
variable {d m : ℕ}

def lengths (k : Fin (d+1)) (S : Set (Pt d)) (x : Pt d) : Pt (d+1) :=
  k.insertNth 1 (fun i => correctedLengthAt 0.157 (fiber S i x))

def TangentialCuts (a : Table (d+1)) (p : ℝ) : Prop :=
  ∀ (k : Fin (d+1)) (m : ℕ) [NeZero m] (A : Set (Cell d m)) (i : Fin d),
    (∫ x in region A, rowInvoice a p k 2.0472 sixNegative (k.succAbove i) (lengths k (region A) x)) ≤
      gridCost (tangentFee a p k i) i A

def area (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, Hex.price (Real.log (correctedLengthAt 0.157 (transverse U I z.2) /
    correctedLengthAt 0.157 (I z.1))) ∂sheet U I

def lateral (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :=
  ∑ x, area (strip (line D k x)) (traceRows I k x)
def secondHt (I : Cell d m → Set ℝ) (x : Cell d m) := height 0.157 (I x)
def firstHt (I : Cell d m → Set ℝ) (x : Cell d m) := firstHeightAt 0.157 (I x)
def badBase (I : Cell d m → Set ℝ) := {x | 0 < secondHt I x}
def badWidth (U : Set ℝ) (I : ℝ → Set ℝ) :=
  (volume.restrict U).real {y | 0 < height 0.157 (I y)}
def recess (I : Cell d m → Set ℝ) :=
  weightSum (fun x => volume.real (I x) / correctedLengthAt 0.157 (I x)) univ

def FirstProjection (d m : ℕ) (p : ℝ) : Prop :=
  ∀ c : Pt d, 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Cell d m → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, x ∈ D ↔ 0 < f x) →
    gMean p c * blockVolume D f + (∑ k, (qMean p c k * projMass D k -
      qHat p c k * (projMass D k - lateral D (subgraph f) k))) ≤ graphPay p c D f

def bill (g t : ℝ) (q : Fin d → ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) :=
  g * blockVolume D (rowLength I) + 2*t*recess I + ∑ j, q j * lateral D I j
def fullBill (a : Table (d+2)) (k : Fin (d+2)) (i : Fin (d+1)) (p : ℝ)
    (A : Set (Cell (d+1) m)) :=
  bill (edgeMean a p (axis k i) (axis k i)) (marginal a p (axis k i) k)
    (fun j => marginal a p (axis k i) (side k i j)) (foot A i) (tracks A i)
def payTwo (α A p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  α*graphPay p c E (fun x => A*v x) + (1-α)*graphPay p c E (fun _ => 0)
end JointEntropy.Grid.Six
