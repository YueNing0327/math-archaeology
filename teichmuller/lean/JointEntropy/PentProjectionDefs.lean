import JointEntropy.PentTriangle
import JointEntropy.FivePacking

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


/-! The discounted kernel of rank-chain (11), restricted to the physical grid.
No rescaling of the row exponent or of the projection is involved. -/
def density (p s : ℝ) := (1-1/p)*p*(p-1)*(1-s)^(p-2)
def cost (s : ℝ) (I : Set ℝ) (u : ℝ) :=
  min s (∫ y in I ∩ Ioo u 1, min 1 (s/(1-y)))
def angle (p : ℝ) (I : Set ℝ) :=
  ∫ u in Ioo (0:ℝ) 1 \ I, ∫ s in Ioo (0:ℝ) 1, cost s I u * density p s
def scaled (p : ℝ) (A : Set (Fin m)) (t : ℝ) := t * angle p (stretch t A)
def tax {d : ℕ} (p : ℝ) (f : Fibres d m) (k : Fin d) (a : Cell d m) (t : ℝ) :=
  ∑ j, ∫ u in Ramp.span j t, scaled p (line (sectionAt f j) k a) u
def angular {d : ℕ} (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (l : Fin d) :=
  ∑ a, tax p (slices A i) l a 1

end JointEntropy.Grid.PentProjection
