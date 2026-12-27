import JointEntropy.BoxRegion
import JointEntropy.LongDefs
import JointEntropy.Weights

noncomputable section
open MeasureTheory Set
namespace Teichmuller
variable {n : ℕ}

def faceAvg (l u : Point n) (i : Fin n) (t : ℝ) (f : Point n → ℝ) : ℝ :=
  (∫ x, f x ∂boxFace l u i t) / (boxFace l u i t).real univ

def rowCharge (a : Table n) (p : ℝ) (l u : Point n) (i : Fin n) : ℝ :=
  (faceAvg l u i (l i) (weight a p i) + faceAvg l u i (u i) (weight a p i)) / (u i - l i)

/-- The bottom face disappears from the cube rather than being exposed. -/
def extraCharge (a : Table n) (p : ℝ) (l u : Point n) (k : Fin n) : ℝ :=
  (faceAvg l u k (u k) (weight a p k) - faceAvg l u k (l k) (weight a p k)) / (u k - l k)
  + ∑ i ∈ Finset.univ.erase k, rowCharge a p l u i

def longTable (n : ℕ) [NeZero n] (p c : ℝ) : Table n := fun i j =>
  if i = 0 then (if j = 0 then 1 else if j = 1 then c else 0)
  else if j = i+1 then (2 * edgeRate p c)^p else 0

def baseRate (n : ℕ) (p c : ℝ) := poleMean p c 1 + ((n:ℝ)-1)*edgeRate p c

def stripLo (n : ℕ) [NeZero n] (v : ℝ) (β : ℕ → ℝ) : Point n := fun i =>
  if i = 0 then 1 else if i = 1 then 1-v else -β i.val

def stripHi (n : ℕ) [NeZero n] (d : ℝ) (β : ℕ → ℝ) : Point n := fun i =>
  if i = 0 then 1+d else if i = 1 then 1 else β i.val

end Teichmuller
