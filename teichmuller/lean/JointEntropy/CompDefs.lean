import JointEntropy.MidCompression
import JointEntropy.MidFrozen

/-! A continuous curvature under the certified staircase. The reference
primitive vanishes at zero; its additive constant cancels in equal-area
comparisons. Profiles carry the unnormalized mass of their label class. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Comp

def slope (u : ℝ) : ℝ := 0.10 - midMass + ∫ t in (0:ℝ)..u, midRequired t
def phi (u : ℝ) : ℝ := ∫ t in (0:ℝ)..u, slope t
def edge (a u : ℝ) : ℝ := phi u + (a-u)*slope u
def upper : ℝ := 0.173*(midMass-0.10)
def tag (l d : ℝ) : ℝ := Real.log l - d/l
def refund (l d : ℝ) : ℝ := l*phi (d/l)
def bill (l d : ℝ) (f : ℝ → ℝ) : ℝ := f (tag l d) + refund l d
def Valid (l d : ℝ) : Prop := d ∈ Icc 0 (Real.log 2*l)
def Step (a : ℝ) : Prop := a ∈ Icc (-0.173) (Real.log 2)

structure Profile (l : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ l
  lower : ∀ {x y : ℝ}, x ≤ y → l*(y-x) ≤ f y-f x
  upper : ∀ {x y : ℝ}, x ≤ y → f y-f x ≤ 1.377*l*(y-x)
  convex : ConvexOn ℝ univ (fun x => f x + 0.153/2*l*x^2)

def delta (A : Set ℝ) := feeAt 0.173 A
def cost (A : Set ℝ) := refund (volume.real A) (delta A)
def curve (r : ℝ) (w : ℝ → ℝ) (A : Set ℝ) (t : ℝ) :=
  ∫ y in A, midRowPrice r (t+w y)
def total (r : ℝ) (w : ℝ → ℝ) (A : Set ℝ) :=
  bill (volume.real A) (delta A) (curve r w A)

end JointEntropy.Comp

