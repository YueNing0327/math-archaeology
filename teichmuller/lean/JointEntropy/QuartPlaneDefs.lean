import JointEntropy.QuartDefs

/-! Rank-chain §6 on a plane, with equal-grid rows. All interval costs
are integrated in true coordinates. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Quart
variable {m : ℕ}
abbrev Rows (m : ℕ) := Fin m → Set (Fin m)
def deck (I : Rows m) := {y | 0 < frac (I y)}
def poor (I : Rows m) := {y | 0 < height 0.173 (strip (I y))}
def col (I : Rows m) (x : Fin m) := {y | x ∈ I y}
def packed (I : Rows m) (x : Fin m) := {y | x.val < (I y).ncard}
def up (I : Rows m) (t : ℝ) := {y | t < frac (I y)}
def pay (f : ℝ → ℝ) (X : Set (Fin m)) := frac X * f (frac X)
def due (p : ℝ) (I : Rows m) :=
  let L := frac (deck I)
  ∫ t in Ioi (0:ℝ), L * kernel p (frac (up I t) / L)
def cost (p : ℝ) (I : Rows m) := frac (deck I)^2 + frac (poor I)^2 - due p I
def matrix {d : ℕ} (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell d m) : Rows m := fun y => slices A i (Function.update x j y)

end JointEntropy.Grid.Quart
