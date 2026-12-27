import JointEntropy.MergeFinish
import JointEntropy.CrossDefs

/-! On the (d+1)-dimensional face all sums below use units m^(-d).
No second wall is taken on a line compressed after changing an axis. -/
noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart

variable {d m : ℕ}
def transfer (p : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (j : Fin d) :=
  projMass D j + projMass (badBase I) j - widthCharge p D (rowLength I) j
def paper (g t : ℝ) (q : Pt d) (p : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) :=
  g * blockVolume D (rowLength I) + 2*t*(seats D + seats (badBase I)) +
    ∑ j, q j * transfer p D I j
def C (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :=
  transfer p (foot A i) (tracks A i) j
def V (A : Set (Cell (d+1) m)) := seats A / m
def N (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :=
  charge (premium p) i A / m
def D₁ (x : ℝ) := 2/x-2
def D₂ (x : ℝ) := if x ≤ 1/2 then 2*Real.sqrt (2/x)-3 else 1/x-1
def pi₀ (f : ℝ → ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :=
  weightSum (fun x => f (frac (line A i x))) A / m
def pi₁ (A : Set (Cell (d+1) m)) := pi₀ D₁ A
def pi₂ (A : Set (Cell (d+1) m)) := pi₀ D₂ A
def tol (L : ℝ) : ℝ := if L ≤ 4/5 then 0 else 0.07

end JointEntropy.Grid.Quart
