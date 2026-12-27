import JointEntropy.SiteClaim
import JointEntropy.CrossTrack

/-! Original directed kernel, with the original (not lowered) graph.
The base can include empty lines. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Function
namespace JointEntropy.Grid.Site
open Ramp JointEntropy.Cross
variable {d m : ℕ}

def atom (p : ℝ) (A : Set (Fin m)) (j : Fin m) :=
  if j ∈ A then 0 else ω p (frac (A ∩ Ioi j))
def direct (p : ℝ) (A : Set (Fin m)) := (∑ j, atom p A j)/(m:ℝ)
def account (p : ℝ) (S : Set (Pt d)) (k : Fin d) :=
  ∫ x in unit d, angle p (fiber S k x)
def scaled (p : ℝ) (A : Set (Fin m)) (t : ℝ) :=
  t * angle p (dilation t⁻¹ (strip A))
abbrev Fibres (d m : ℕ) := Cell d m → Set (Fin m)
def sectionAt (f : Fibres d m) (j : Fin m) := {x | j ∈ f x}
def tax (p : ℝ) (f : Fibres d m) (k : Fin d) (x : Cell d m) (t : ℝ) :=
  ∑ j, ∫ u in span j t, scaled p (line (sectionAt f j) k x) u
def lossCost (p : ℝ) (f : Fibres d m) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => tax p f k x t)
def bill (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  ∑ j, (qMean p c j * proj D j t - qHat p c j * lossCost p f j t)

def widthSum (f : Fibres d m) (t : ℝ) :=
  ∑ x, mass x t * len (f x) t
def border (f : Fibres (d+1) m) (k : Fin (d+1)) (i : Fin m) : Fibres d m :=
  fun x => f (k.insertNth i x)

def join (A : Set (Fin m)) (w : ℝ → ℝ) (t : ℝ) :=
  w 0 + ∑ i ∈ A.toFinset, (w (min (edgeTop i) t) - w (min ((i.val:ℝ)/m) t))
def tab (p : ℝ) (c : Pt d) (A : Set (Fin m)) (y : Pt d) (t : ℝ) :=
  join A (fun v => rootCost p c v y) t
def virtual (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  weightSum (fun x => ∫ y in productBox x t, tab p c (f x) y t) D

def realWall (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  weightSum (fun x => ∫ y in productBox x t, tab p c (f x) (k.insertNth t y) t) D
def stands (D : Set (Cell d m)) (f : Fibres d m) := ∀ x, x ∉ D → f x = ∅
def Virtual (d m : ℕ) (p : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Fibres d m), stands D f →
    ∀ t ∈ Icc (0:ℝ) 1,
    gMean p c * widthSum f t + bill p c D f t ≤ virtual p c D f t

end JointEntropy.Grid.Site
