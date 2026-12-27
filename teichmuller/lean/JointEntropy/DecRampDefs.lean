import JointEntropy.DecDefs
import JointEntropy.RampFinish

/-! Specialize just the price-dependent summands of the clipped
induction. Keep the same physical grid, level partition, and coarea. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
variable {d m : ℕ}

def quote (r : ℝ) (A : Set (Fin m)) (t : ℝ) :=
  unitCost (Ten.B r) (dilation t⁻¹ (cut A t))

def price (r : ℝ) (A : Set (Fin m)) (a t : ℝ) :=
  Ten.price r (Real.log (len A t) - penalty A t / len A t - Real.log (min a t))

def band (r : ℝ) (f : Fin m → ℝ) (h t : ℝ) :=
  ∑ i, (stack f h).indicator (fun j => width j t * price r (stack f h) (f j) t) i

def plane (r : ℝ) (f : Fin m → ℝ) (t : ℝ) :=
  ∑ h ∈ marks f, thick f h t * band r f h t

def invoiceLine (r : ℝ) (A : Set (Fin m)) (t : ℝ) := len A t * quote r A t

def net (p r : ℝ) (c : Pt d) (k : Fin d) (f : Fin m → ℝ) (t : ℝ) :=
  (qMean p c k - qHat p c k)*(len (deck f) t)^2 + qHat p c k * plane r f t

def prices (r : ℝ) (f : Cell d m → ℝ) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => plane r (strand f k x) t)

def dues (r : ℝ) (D : Set (Cell d m)) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => invoiceLine r (line D k x) t)

def demand (p r : ℝ) (c : Pt d) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ k, axes k t (fun x => net p r c k (strand f k x) t)

def Claim (d m : ℕ) (p r : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ (f : Cell d m → ℝ), (∀ x, 0 ≤ f x) →
  ∀ t ∈ Icc (0:ℝ) 1, gMean p c * bulk f t + demand p r c f t ≤ pay p c (active f 0) f t

def speed (r : ℝ) (f : Fin m → ℝ) (i : Fin m) (h t : ℝ) :=
  starts f h t * band r f h t + thick f h t * (entry f i h t - lowering f h t)

def planeRate (r : ℝ) (f : Fin m → ℝ) (i : Fin m) (t : ℝ) :=
  (if 0 < f i then 2*t else 0) - invoiceLine r (high f t) t

def sliced (p r : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ j : Fin d, axes j t (fun x => net p r c (k.succAbove j) (strand f j x) t)

def drate (p r : ℝ) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ) (i : Fin m) (t : ℝ) :=
  (∑ k, (2*qMean p c k*(t*totalArea (active (onFace f k i) 0) t) +
    sliced p r c k (onFace f k i) t)) -
    ∑ k, qHat p c k*dues r (active f t) k t

end JointEntropy.Grid.Dec.Ramp
