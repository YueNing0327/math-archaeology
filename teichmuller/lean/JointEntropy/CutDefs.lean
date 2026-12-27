import JointEntropy.GridInvoiceDefs
import JointEntropy.GridMean
import JointEntropy.FlowSettlement

/-! The positive-orthant grid criterion. The jump at the last cell
sees an exterior value of zero; there is no left wall at coordinate
zero. The integral over an entire cell, multiplied by m, is the true
area integral on its upper face, not a point quadrature. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

def topPoint (x : Cell d m) : Pt d := fun j => ((x j).val+1 : ℝ)/m

def after (x : Cell d m) (i : Fin d) (v : Cell d m → ℝ) :=
  if h : (x i).val+1 < m then v (update x i ⟨(x i).val+1,h⟩) else 0

def topWall (w : Pt d → ℝ) (i : Fin d) (x : Cell d m) :=
  (m:ℝ) * ∫ y in box x, w (update y i (topPoint x i))

def gridVar (w : Pt d → ℝ) (i : Fin d) (v : Cell d m → ℝ) :=
  ∑ x, topWall w i x * |v x - after x i v|

def gridCost (w : Pt d → ℝ) (i : Fin d) (A : Set (Cell d m)) :=
  gridVar w i (A.indicator (fun _ => 1))

def cellPay (g : Pt d → ℝ) (v : Cell d m → ℝ) :=
  ∑ x, (∫ y in box x, g y) * v x

def Cuts (g : Pt d → ℝ) (w : Fin d → Pt d → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (A : Set (Cell d m)),
    (∫ y in region A, g y) ≤ ∑ i, gridCost (w i) i A

def smoothVar (w : Pt d → ℝ) (i : Fin d) (u : Pt d → ℝ) :=
  (∫ y in unit d, w y * |direction u i y|) +
    ∫ y in unit d, w (update y i 1)*u (update y i 1)

def SmoothCut (g : Pt d → ℝ) (w : Fin d → Pt d → ℝ) : Prop :=
  ∀ u : Pt d → ℝ, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
    (∫ y in unit d, g y*u y) ≤ ∑ i, smoothVar (w i) i u

def normalFee (a : Table (d+1)) (p : ℝ) (k : Fin (d+1)) (y : Pt d) :=
  radial a p k (k.insertNth 1 y)

def tangentFee (a : Table (d+1)) (p : ℝ) (k : Fin (d+1)) (i : Fin d) (y : Pt d) :=
  weight a p (k.succAbove i) (k.insertNth 1 y)

def FaceCuts (a : Table (d+1)) (p C : ℝ) : Prop :=
  ∀ k : Fin (d+1), Cuts (fun y => C - normalFee a p k y) (tangentFee a p k)

def FaceSmooth (a : Table (d+1)) (p C : ℝ) : Prop :=
  ∀ k : Fin (d+1), SmoothCut (fun y => C - normalFee a p k y) (tangentFee a p k)

abbrev Sign (d : ℕ) := Fin d → Bool

def reflectPt (e : Sign d) (y : Pt d) : Pt d :=
  fun j => if e j then y j else -y j

def liftPt (k : Fin (d+1)) (e : Sign d) (y : Pt d) : Pt (d+1) :=
  k.insertNth 1 (reflectPt e y)

def lengths (k : Fin (d+1)) (S : Set (Pt d)) (x : Pt d) : Pt (d+1) :=
  k.insertNth 1 (fun i => correctedLengthAt 0.173 (fiber S i x))

def TangentialCuts (a : Table (d+1)) (p F : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ (k : Fin (d+1)) (m : ℕ) [NeZero m] (A : Set (Cell d m)) (i : Fin d),
    (∫ x in region A, rowInvoice a p k F B (k.succAbove i) (lengths k (region A) x)) ≤
      gridCost (tangentFee a p k i) i A

end JointEntropy.Grid

