import JointEntropy.RampFinish
import JointEntropy.RampBoxDerivative

/-! Position-sensitive projections on a clipped cube. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ}

def B (A : Set (Fin m)) (t : ℝ) := (∫ y in cut A t, y) + (len A t)^2/2

def proj (E : Set (Cell d m)) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => B (line E k x) t)
def piece (E : Set (Cell (d+1) m)) (k : Fin (d+1)) (i : Fin m) :=
  {x : Cell d m | k.insertNth i x ∈ E}
def money (E : Set (Cell d m)) (w : Pt d → ℝ) (u : ℝ) :=
  weightSum (fun x => ∫ y in productBox x u, w y) E
def coeffs (p : ℝ) (c : Pt d) (u : ℝ) : Pt d := fun j => c j * u^p
def base (p : ℝ) (c : Pt d) (u : ℝ) := gMean p (coeffs p c u)
def unitRate (p : ℝ) (c : Pt d) (j : Fin d) (u : ℝ) :=
  ∫ x in unit d, c j * u^(p-1) * |x j|^p * disc p (powerSum p (coeffs p c u) x)
def debit (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (u : ℝ) :=
  base p c u * totalArea E u + ∑ k, unitRate p c k u * proj E k u
def claim (d m : ℕ) (p : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ E : Set (Cell d m), ∀ u ∈ Icc (0:ℝ) 1,
    debit p c E u ≤ money E (rootCost p c 1) u

def faceBill (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (E : Set (Cell d m)) (u : ℝ) :=
  (base p c u + 2*u*unitRate p c k u) * totalArea E u +
    ∑ j, unitRate p c (k.succAbove j) u * proj E j u
def inflow (p : ℝ) (c : Pt (d+1)) (E : Set (Cell (d+1) m)) (i : Fin m) (u : ℝ) :=
  ∑ k, faceBill p c k (piece E k i) u
def sliceSum (w : Pt (d+1) → ℝ) (E : Set (Cell (d+1) m)) (i : Fin m) (t : ℝ) :=
  ∑ k, money (piece E k i) (fun y => w (k.insertNth t y)) t
def value (g : ℝ) (q : Pt d) (E : Set (Cell d m)) (u : ℝ) :=
  g * totalArea E u + ∑ k, q k * proj E k u
def faceValue (g : ℝ) (q : Pt (d+1)) (k : Fin (d+1)) (E : Set (Cell d m)) (t : ℝ) :=
  value (g+2*t*q k) (fun j => q (k.succAbove j)) E t

end JointEntropy.Grid.Site
