import JointEntropy.HexGridTest

noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate penalty entry
variable {d m : ℕ}

def entry (f : Fin m → ℝ) (i : Fin m) (h t : ℝ) :=
  if h ≤ f i then t / min (f i) t +
    ∑ j ∈ (stack f h).toFinset, width j t / min (min (f j) t) (min (f i) t) else 0

def penalty (A : Set (Fin m)) (t : ℝ) := feeAt 0.157 (cut A t)
def quote (A : Set (Fin m)) (t : ℝ) :=
  unitCost (dilation t⁻¹ (cut A t))

def price (A : Set (Fin m)) (a t : ℝ) :=
  Hex.price (Real.log (len A t) - penalty A t / len A t - Real.log (min a t))

def band (f : Fin m → ℝ) (h t : ℝ) :=
  ∑ i, (stack f h).indicator (fun j => width j t * price (stack f h) (f j) t) i

def plane (f : Fin m → ℝ) (t : ℝ) :=
  ∑ h ∈ marks f, thick f h t * band f h t

def invoiceLine (A : Set (Fin m)) (t : ℝ) := len A t * quote A t

def net (p : ℝ) (c : Pt d) (k : Fin d) (f : Fin m → ℝ) (t : ℝ) :=
  (qMean p c k - qHat p c k)*(len (deck f) t)^2 + qHat p c k * plane f t

def prices (f : Cell d m → ℝ) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => plane (strand f k x) t)

def dues (D : Set (Cell d m)) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => invoiceLine (line D k x) t)

def demand (p : ℝ) (c : Pt d) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ k, axes k t (fun x => net p c k (strand f k x) t)

def Claim (d m : ℕ) (p : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ (f : Cell d m → ℝ), (∀ x, 0 ≤ f x) →
  ∀ t ∈ Icc (0:ℝ) 1, gMean p c * bulk f t + demand p c f t ≤ pay p c (active f 0) f t

def speed (f : Fin m → ℝ) (i : Fin m) (h t : ℝ) :=
  starts f h t * band f h t + thick f h t * (entry f i h t - lowering f h t)

def planeRate (f : Fin m → ℝ) (i : Fin m) (t : ℝ) :=
  (if 0 < f i then 2*t else 0) - invoiceLine (high f t) t

def sliced (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ j : Fin d, axes j t (fun x => net p c (k.succAbove j) (strand f j x) t)

def drate (p : ℝ) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ) (i : Fin m) (t : ℝ) :=
  (∑ k, (2*qMean p c k*(t*totalArea (active (onFace f k i) 0) t) +
    sliced p c k (onFace f k i) t)) -
    ∑ k, qHat p c k*dues (active f t) k t

end JointEntropy.Grid.Six.Ramp


