import JointEntropy.TransferDefs
import JointEntropy.GridPhysical

/-! At the i-th free coordinate of the k-th face, keep the original
table. The index j in the base has lost TWO coordinates. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

def slices (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (x : Cell d m) :=
  {t : Fin m | i.insertNth t x ∈ A}
def tracks (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (x : Cell d m) :=
  strip (slices A i x)
def foot (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :=
  {x : Cell d m | 0 < rowLength (tracks A i) x}

def recess (I : Cell d m → Set ℝ) :=
  weightSum (fun x => volume.real (I x) / correctedLengthAt 0.173 (I x)) Set.univ
def seats (D : Set (Cell d m)) := weightSum (fun _ => 1) D
def bill (g t : ℝ) (q : Fin d → ℝ) (r : ℝ) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) :=
  g * blockVolume D (rowLength I) + 2*t*recess I + ∑ j, q j * lateral r D I j

def edgeTop (j : Fin m) := ((j.val:ℝ)+1)/m
def jump (S : Set (Fin m)) (j : Fin m) :=
  |S.indicator (fun _ => (1:ℝ)) j -
    (if h : j.val+1 < m then S.indicator (fun _ => (1:ℝ)) ⟨j.val+1,h⟩ else 0)|
def fence (S : Set (Fin m)) (w : ℝ → ℝ) := ∑ j, w (edgeTop j) * jump S j

def merged (c : Pt (d+1)) (i : Fin (d+1)) : Pt d :=
  fun j => c (i.succAbove j)/(1+c i)
def boost (p : ℝ) (c : Pt (d+1)) (i : Fin (d+1)) := (1+c i)^(1/p)
def tilt (c : Pt (d+1)) (i : Fin (d+1)) := c i/(1+c i)

variable (a : Table (d+2)) (k : Fin (d+2)) (i : Fin (d+1))
def axis := k.succAbove i
def crossIndex := (Fin.exists_succAbove_eq (k.ne_succAbove i)).choose
def side (j : Fin d) := k.succAbove (i.succAbove j)
def core := relative a (axis k i)
def selfScale (p : ℝ) := (a (axis k i) (axis k i))^(1/p)
def fullScale (p : ℝ) := selfScale a k i p * boost p (core a k i) (crossIndex k i)
def baseCoeff := merged (core a k i) (crossIndex k i)
def fullBill (p r : ℝ) (A : Set (Cell (d+1) m)) :=
  bill (edgeMean a p (axis k i) (axis k i)) (marginal a p (axis k i) k)
    (fun j => marginal a p (axis k i) (side k i j)) r (foot A i) (tracks A i)

end JointEntropy.Grid
