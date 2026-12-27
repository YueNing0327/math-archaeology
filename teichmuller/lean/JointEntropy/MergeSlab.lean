import JointEntropy.MergeDefs
import JointEntropy.TransferScan

noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ}

def tablePrice (r : ℝ) (I : Fin m → Set (Fin m)) (j t : Fin m) :=
  midRowPrice r (Real.log (correctedLengthAt 0.173 (strip {s | t ∈ I s}) /
    correctedLengthAt 0.173 (strip (I j))))

def cellLength (A : Set (Cell d m)) (x : Cell d m) (j : Fin d) :=
  correctedLengthAt 0.173 (strip (line A j x))

def cellSide (r : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) (x : Cell (d+1) m) :=
  midRowPrice r (Real.log (cellLength A x (i.succAbove j) / cellLength A x i))

end JointEntropy.Grid
