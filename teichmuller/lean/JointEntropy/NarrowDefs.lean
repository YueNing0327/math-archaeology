import JointEntropy.LowDefs

/-! Prices on the grid with the original displacement 1/6. The same
grid, kernel and positive-orthant integration are used in all branches. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Narrow
open JointEntropy.Low (Tariff)
variable {d m : ℕ}

def unitCost (P : Tariff) (A : Set ℝ) := verticalCost A + P.B (verticalCost A)
def invoice (P : Tariff) (S : Set (Pt d)) (k : Fin d) :=
  ∫ x in unit d, volume.real (fiber S k x) * unitCost P (fiber S k x)
def NormalTest (p : ℝ) (c : Pt d) (P : Tariff) : Prop :=
  ∀ S : Set (Pt d), MeasurableSet S → S ⊆ unit d →
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * ∫ x in S, unitCost P (fiber S k x)
def lengths (k : Fin (d+1)) (S : Set (Pt d)) (x : Pt d) : Pt (d+1) :=
  k.insertNth 1 (fun i => correctedLength (fiber S i x))

def TangentialCuts (a : Table (d+1)) (p : ℝ) (P : Tariff) : Prop :=
  ∀ (k : Fin (d+1)) (m : ℕ) [NeZero m] (A : Set (Cell d m)) (i : Fin d),
    (∫ x in region A, rowInvoice a p k P.F P.B (k.succAbove i) (lengths k (region A) x)) ≤
      gridCost (tangentFee a p k i) i A

def area (P : Tariff) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, Low.price P (Real.log (correctedLength (transverse U I z.2) /
    correctedLength (I z.1))) ∂sheet U I

def lateral (P : Tariff) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (k : Fin d) :=
  ∑ x, area P (strip (line D k x)) (traceRows I k x)
def secondHt (I : Cell d m → Set ℝ) (x : Cell d m) := height (1/6) (I x)
def firstHt (I : Cell d m → Set ℝ) (x : Cell d m) := firstHeight (I x)
def badBase (I : Cell d m → Set ℝ) := {x | 0 < secondHt I x}
def badWidth (U : Set ℝ) (I : ℝ → Set ℝ) :=
  (volume.restrict U).real {y | 0 < height (1/6) (I y)}
def recess (I : Cell d m → Set ℝ) :=
  weightSum (fun x => volume.real (I x) / correctedLength (I x)) univ

def FirstProjection (d m : ℕ) (P : Tariff) (p : ℝ) : Prop :=
  ∀ c : Pt d, 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Cell d m → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, x ∈ D ↔ 0 < f x) →
    gMean p c * blockVolume D f + (∑ k, (qMean p c k * projMass D k -
      qHat p c k * (projMass D k - lateral P D (subgraph f) k))) ≤ graphPay p c D f

def bill (g t : ℝ) (q : Fin d → ℝ) (P : Tariff) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) :=
  g * blockVolume D (rowLength I) + 2*t*recess I + ∑ j, q j * lateral P D I j
def fullBill (a : Table (d+2)) (k : Fin (d+2)) (i : Fin (d+1)) (p : ℝ)
    (P : Tariff) (A : Set (Cell (d+1) m)) :=
  bill (edgeMean a p (axis k i) (axis k i)) (marginal a p (axis k i) k)
    (fun j => marginal a p (axis k i) (side k i j)) P (foot A i) (tracks A i)
def payTwo (α A p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ) :=
  α*graphPay p c E (fun x => A*v x) + (1-α)*graphPay p c E (fun _ => 0)
def CanPay (p α A : ℝ) : Prop :=
  ∀ {Y l g v : ℝ}, 0 ≤ Y → 0 ≤ v → v ≤ l/2 → (12*Real.log 2)*v ≤ g →
    let w := endpointWeight p 1 Y
    w (l-v) + α*w (A*v) + (1-α)*w 0 ≤ w (l+g)+w g

end JointEntropy.Grid.Narrow
