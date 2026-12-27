import JointEntropy.CompRectangle
import JointEntropy.CompSupermod

/-! Frozen profiles with a loss paid only on the block being paired.
No property of the minimizing prefix as a differentiable function of a
filling parameter is required. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Pairing
abbrev tag := Comp.tag
abbrev Valid := Comp.Valid

def L (d : ℝ) := 1 + 0.6932 + d
def slack (d z : ℝ) := (L d - 1)*(1-Real.exp (-z))

structure Pair (d z x y a b : ℝ) : Prop where
  hz : 0 ≤ z
  hx : x ∈ Icc 0 (L d)
  hy : y ∈ Icc 0 (L d)
  gap : x - slack d z ≤ y
  move : a ≤ b
  displacement : b-a ≤ z + slack d z

structure Plan where
  d : ℝ
  M : ℝ
  μ : ℝ
  hd : d ∈ Icc (0:ℝ) 0.173
  hm : 0 ≤ M
  hμ : 0 ≤ μ

def Controlled (P : Plan) (φ m : ℝ → ℝ) : Prop :=
  Continuous m ∧ (∀ t, HasDerivAt φ (1+m t) t) ∧ (∀ t, m t ∈ Icc 0 P.M) ∧
  ∀ {z x y a b}, Pair P.d z x y a b → x*m a - Real.exp (-z)*y*m b ≤ z+P.μ

structure Profile (P : Plan) (l : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ l
  lower : ∀ {x y : ℝ}, x ≤ y → l*(y-x) ≤ f y-f x
  upper : ∀ {x y : ℝ}, x ≤ y → f y-f x ≤ (1+P.M)*l*(y-x)
  diff : ∀ x, HasDerivAt f (deriv f x) x
  compare : ∀ {z x y a b}, Pair P.d z x y a b →
    x*(deriv f a-l) - Real.exp (-z)*y*(deriv f b-l) ≤ l*(z+P.μ)

def Step (P : Plan) (a : ℝ) := a ∈ Icc (-P.d) (Real.log 2)
def margin (l e a : ℝ) (f g : ℝ → ℝ) :=
  g (tag l e) + (1+e/l-a)*(deriv f (tag l e)/l)
def bill (l e : ℝ) (f : ℝ → ℝ) := f (tag l e)
def flow (l e a : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  bill (l+t) (e+a*t) (fun z => f z+t*g z)
def curve (φ w : ℝ → ℝ) (A : Set ℝ) (t : ℝ) :=
  ∫ y in A, φ (t+w y)
def total (P : Plan) (φ w : ℝ → ℝ) (A : Set ℝ) :=
  bill (volume.real A) (feeAt P.d A) (curve φ w A)

end JointEntropy.Pairing
