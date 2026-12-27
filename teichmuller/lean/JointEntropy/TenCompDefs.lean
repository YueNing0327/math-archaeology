import JointEntropy.TenStairDefs

/-! The shifted compensator in dimension ten has a different curvature.
Use a comparison of slopes by an exponential, not a global constant
curvature substitute. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp

abbrev tag := JointEntropy.Comp.tag
abbrev Valid := JointEntropy.Comp.Valid
abbrev Step := JointEntropy.Comp.Step
abbrev ratio := JointEntropy.Comp.ratio
abbrev axis := JointEntropy.Comp.axis
abbrev delta := JointEntropy.Comp.delta

def slope (u : ℝ) : ℝ := 0.10 - midMass + ∫ t in (0:ℝ)..u, midRequired t
def phi (u : ℝ) : ℝ := ∫ t in (0:ℝ)..u, slope t
def edge (a u : ℝ) : ℝ := phi u + (a-u)*slope u
def upper : ℝ := 0.173*(midMass-0.10)
def refund (l d : ℝ) : ℝ := l*phi (d/l)
def bill (l d : ℝ) (f : ℝ → ℝ) : ℝ := f (tag l d) + refund l d
def cost (A : Set ℝ) := refund (volume.real A) (delta A)
def curve (r : ℝ) (w : ℝ → ℝ) (A : Set ℝ) (t : ℝ) :=
  ∫ y in A, price r (t+w y)
def total (r : ℝ) (w : ℝ → ℝ) (A : Set ℝ) :=
  bill (volume.real A) (delta A) (curve r w A)

def decay (l m h : ℝ) := (l-(l-1.58*m)*Real.exp ((1.58/3.125)*h))/1.58
structure Profile (l : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ l
  lower : ∀ {x y : ℝ}, x ≤ y → l*(y-x) ≤ f y-f x
  upper : ∀ {x y : ℝ}, x ≤ y → f y-f x ≤ 1.431*l*(y-x)
  right : ∀ x, HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x
  compare : ∀ {x y : ℝ}, x ≤ y →
    decay l (derivWithin f (Ioi x) x-l) (y-x) ≤ derivWithin f (Ioi y) y-l

def flow (l d b : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  bill (l+t) (d+b*t) (fun z => f z + t*g z)

def model (l d a b m t : ℝ) :=
  let u := ratio l d b t
  let R := axis l d b t
  R + (1+u-a)*(1+l/(l+t)*decay 1 m (R-tag l d)) + edge a u

def margin (l d a : ℝ) (f g : ℝ → ℝ) :=
  g (tag l d) + (1+d/l-a)*(derivWithin f (Ioi (tag l d)) (tag l d)/l) + edge a (d/l)

end JointEntropy.Ten.Comp



