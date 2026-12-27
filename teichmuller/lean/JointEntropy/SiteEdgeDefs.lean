import JointEntropy.SiteLocalDefs

/-! Edge prices at full scale on the fixed face; in parallel with
Quart.C but computed from the uncompressed lines. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Site
open Ramp
variable {d m : ℕ}
def angular (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :=
  ∑ x, tax p (slices A i) j x 1
def Aprice (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :=
  position (foot A i) j + position (badBase (tracks A i)) j - angular p A i j
def seatsPay (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (D : Set (Cell d m)) (f : Fibres d m) :=
  ∑ x ∈ D.toFinite.toFinset, avg x (fun y => tab p c (f x) (k.insertNth 1 y) 1)
def blank (d m : ℕ) : Fibres d m := fun _ => ∅

end JointEntropy.Grid.Site
