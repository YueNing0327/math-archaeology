import JointEntropy.PentRange
import JointEntropy.QuartRange
import JointEntropy.IntervalCover

/-! Common scalar definitions for the minimum-coordinate triangle.
All arguments are real. b is the bad-line measure on a normalized slice;
it is not the measure on the original unscaled unit face. -/
noncomputable section
namespace JointEntropy.Cross
open Real Set

def P : ℝ := 13.1
def γ : ℝ := 121/131
def ω (p v : ℝ) := (1-1/p)*(1-(1-v)^p)
def rate (b : ℝ) : ℝ := if b ≤ 1/2 then 1 else 0.83
def cap (l : ℝ) : ℝ := if l = 1 then 0.68 else 0.71
def H (l a : ℝ) := sSup ((fun v => ω P v-l*v) '' Icc 0 a)
def G (b s : ℝ) := b/s+1/b-3+s
def Q (s : ℝ) := s+2/√s-3
def U (s : ℝ) := min 0.30 (Q s)
def F (b q : ℝ) := if b*q ≤ 1 then q+1/b else 2*√(q/b)
def gap (b y : ℝ) := max 0 (γ-(1-0.71*y)/b)
def T (l h x : ℝ) := x*h+l/4*(max 0 (h/l-x))^2
def bill (l b s a d : ℝ) :=
  T l (H l a) (1-s-d)-a*G b s-(s-a)*U s-d*(0.30-ω P s+l*a)
def High : Prop :=
  ∀ {b s a d : ℝ}, b ∈ Ioc (0:ℝ) 0.71 → s ∈ Ioc (0:ℝ) 1 → a ∈ Icc 0 s →
    d ∈ Icc 0 b → bill (rate b) b s a d ≤ 0.85*b
def lower (v : ℝ) := γ*(1-(1-v)^13*(1-v/10))
def upper (v : ℝ) := γ*(1-10*(1-v)^14/(1+9*(1-v)))
def floorH (l a : ℝ) :=
  let v := min a (1/6)
  lower v-l*v
def topH (l a : ℝ) :=
  if a ≤ 1/6 then min (cap l) (upper a-l*a) else cap l
def floorU (s : ℝ) := min 0.30 (3*(1-s)^2/4)

end JointEntropy.Cross
