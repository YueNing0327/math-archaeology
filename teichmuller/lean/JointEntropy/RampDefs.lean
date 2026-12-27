import JointEntropy.MergeFinish
import JointEntropy.MergeRebate

/-! The physical cube grows to side t. Heights and every interval
are clipped, without moving the grid origin. The same clipping is used
in the dimension induction. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ}

/-- Right upper tangent, with an actual local majorant. -/
def Jet (F : ℝ → ℝ) (t b : ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (v : ℝ), HasDerivWithinAt G v (Ici t) t ∧ v ≤ b ∧
    G t = F t ∧ ∀ᶠ s in 𝓝[≥] t, F s ≤ G s

def cut (A : Set (Fin m)) (t : ℝ) := strip A ∩ Ioo 0 t
def span (i : Fin m) (t : ℝ) := segment i ∩ Ioo 0 t
def width (i : Fin m) (t : ℝ) := volume.real (span i t)
def len (A : Set (Fin m)) (t : ℝ) := volume.real (cut A t)
def penalty (A : Set (Fin m)) (t : ℝ) := 2*Real.log 2 * height 0.173 (cut A t)
def quote (r : ℝ) (A : Set (Fin m)) (t : ℝ) :=
  unitCost (midB r) (dilation t⁻¹ (cut A t))

def marks (f : Fin m → ℝ) := Finset.univ.image f
def floorAt (f : Fin m → ℝ) (h : ℝ) :=
  sSup (insert 0 (Set.range f ∩ Iio h))
def thick (f : Fin m → ℝ) (h t : ℝ) := min h t - min (floorAt f h) t
def stack (f : Fin m → ℝ) (h : ℝ) := {i | h ≤ f i}
def high (f : Fin m → ℝ) (t : ℝ) := {i | t < f i}
def deck (f : Fin m → ℝ) := high f 0

def price (r : ℝ) (A : Set (Fin m)) (a t : ℝ) :=
  midRowPrice r (Real.log (len A t) - penalty A t / len A t - Real.log (min a t))

def band (r : ℝ) (f : Fin m → ℝ) (h t : ℝ) :=
  ∑ i, (stack f h).indicator (fun j => width j t * price r (stack f h) (f j) t) i

def plane (r : ℝ) (f : Fin m → ℝ) (t : ℝ) :=
  ∑ h ∈ marks f, thick f h t * band r f h t

def invoiceLine (r : ℝ) (A : Set (Fin m)) (t : ℝ) := len A t * quote r A t
def net (p r : ℝ) (c : Pt d) (k : Fin d) (f : Fin m → ℝ) (t : ℝ) :=
  (qMean p c k - qHat p c k)*(len (deck f) t)^2 + qHat p c k * plane r f t

def productBox (x : Cell d m) (t : ℝ) := univ.pi (fun j => span (x j) t)
def mass (x : Cell d m) (t : ℝ) := ∏ j, width (x j) t
def omitMass (x : Cell d m) (k : Fin d) (t : ℝ) :=
  ∏ j ∈ Finset.univ.erase k, width (x j) t
def strand (f : Cell d m → ℝ) (k : Fin d) (x : Cell d m) : Fin m → ℝ :=
  fun i => f (update x k i)

def active (f : Cell d m → ℝ) (t : ℝ) := {x | t < f x}
def onFace (f : Cell (d+1) m → ℝ) (k : Fin (d+1)) (i : Fin m) : Cell d m → ℝ :=
  fun x => f (k.insertNth i x)

def axes (k : Fin d) (t : ℝ) (P : Cell d m → ℝ) :=
  (1/(m:ℝ)) * ∑ x, omitMass x k t * P x
def projection (D : Set (Cell d m)) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => (len (line D k x) t)^2)
def prices (r : ℝ) (f : Cell d m → ℝ) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => plane r (strand f k x) t)
def dues (r : ℝ) (D : Set (Cell d m)) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => invoiceLine r (line D k x) t)
def demand (p r : ℝ) (c : Pt d) (f : Cell d m → ℝ) (t : ℝ) :=
  ∑ k, axes k t (fun x => net p r c k (strand f k x) t)
def bulk (f : Cell d m → ℝ) (t : ℝ) := ∑ x, mass x t * min (f x) t
def totalArea (D : Set (Cell d m)) (t : ℝ) := weightSum (fun x => mass x t) D
def pay (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Cell d m → ℝ) (t : ℝ) :=
  weightSum (fun x => ∫ y in productBox x t, rootCost p c (min (f x) t) y) D
def normal (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (t : ℝ) :=
  weightSum (fun x => ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t))) D
def Claim (d m : ℕ) (p r : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ (f : Cell d m → ℝ), (∀ x, 0 ≤ f x) →
  ∀ t ∈ Icc (0:ℝ) 1, gMean p c * bulk f t + demand p r c f t ≤ pay p c (active f 0) f t

end JointEntropy.Grid.Ramp
