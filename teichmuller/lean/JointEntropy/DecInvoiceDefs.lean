import JointEntropy.DecDefs
import JointEntropy.MergeSlab

/-! Ten-dimensional invoices. The occupied strips, cell lengths, and
reciprocal-length term are the same as for the original grid. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Dec
variable {d m : ℕ}

def tablePrice (r : ℝ) (I : Fin m → Set (Fin m)) (j t : Fin m) :=
  Ten.price r (Real.log (correctedLengthAt 0.173 (strip {s | t ∈ I s}) /
    correctedLengthAt 0.173 (strip (I j))))

def cellSide (r : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    (x : Cell (d+1) m) :=
  Ten.price r (Real.log (cellLength A x (i.succAbove j) / cellLength A x i))

def bill (g t : ℝ) (q : Fin d → ℝ) (r : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) :=
  g * blockVolume D (rowLength I) + 2*t*recess I + ∑ j, q j * lateral r D I j

def fullBill (a : Table (d+2)) (k : Fin (d+2)) (i : Fin (d+1)) (p r : ℝ)
    (A : Set (Cell (d+1) m)) :=
  bill (edgeMean a p (axis k i) (axis k i)) (marginal a p (axis k i) k)
    (fun j => marginal a p (axis k i) (side k i j)) r (foot A i) (tracks A i)

end JointEntropy.Grid.Dec

