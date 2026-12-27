import JointEntropy.BestBox
import JointEntropy.FromSmooth

/-! Physical-coordinate form of the smooth face test. Cones are taken
with respect to the chosen half-widths, not the isotropic Euclidean norm. -/
noncomputable section
namespace Teichmuller
open MeasureTheory Set Function
open scoped ENNReal

variable {n : ℕ}

def direction (u : Point n → ℝ) (i : Fin n) (x : Point n) :=
  fderiv ℝ u x (Pi.single i 1)

def scaleAt (s : Point n) (i : Fin n) (x : Point n) := |x i| / s i

def cone (s : Point n) (k : Fin n) :=
  {x : Point n | ∀ j, j ≠ k → scaleAt s j x < scaleAt s k x}

/-- Radius along i fixed by all the *other* coordinates. -/
def radius (s : Point n) (i : Fin n) (x : Point n) : ℝ :=
  s i * (Finset.univ.sup' ⟨i, Finset.mem_univ _⟩
    (fun j => if j = i then (0:ℝ) else scaleAt s j x))

def radial (a : Table n) (p : ℝ) (i : Fin n) (x : Point n) :=
  a i i * |x i|^(p-1) * (weight a p i x)^(1-p)

def boundaryPair (a : Table n) (p : ℝ) (u : Point n → ℝ) (i : Fin n) (x : Point n) (r : ℝ) :=
  weight a p i (update x i (-r)) * u (update x i (-r)) +
  weight a p i (update x i r) * u (update x i r)

def variationTerm (a : Table n) (p : ℝ) (u : Point n → ℝ) (i : Fin n) (x : Point n) :=
  weight a p i x * |direction u i x|

def angularTerm (a : Table n) (p : ℝ) (s : Point n) (u : Point n → ℝ)
    (i : Fin n) (x : Point n) :=
  let r := radius s i x
  if |x i| < r then variationTerm a p u i x + boundaryPair a p u i x r / (2*r)
  else radial a p i x * u x

def faceSize (s : Point n) (k : Fin n) (t : ℝ) : Point n := (|t|/s k) • s

def faceLaw (s : Point n) (k : Fin n) (t : ℝ) :=
  boxFace (-(faceSize s k t)) (faceSize s k t) k t

/-- The terms charged to a single physical face. The second summand of
the tangential formula integrates to the two actual end walls. -/
def faceTerm (a : Table n) (p : ℝ) (s : Point n) (u : Point n → ℝ)
    (k : Fin n) (t : ℝ) (i : Fin n) (x : Point n) :=
  if i = k then radial a p i x * u x
  else variationTerm a p u i x +
    boundaryPair a p u i x (faceSize s k t i) / (2*faceSize s k t i)

def SmoothFaces (a : Table n) (p : ℝ) (s : Point n) (C : ℝ) : Prop :=
  ∀ u : Point n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
  ∀ k : Fin n, ∀ t : ℝ, t ≠ 0 →
    (∫⁻ x, ENNReal.ofReal (C*u x) ∂faceLaw s k t) ≤
      ∫⁻ x, ∑ i, ENNReal.ofReal (faceTerm a p s u k t i x) ∂faceLaw s k t

end Teichmuller
