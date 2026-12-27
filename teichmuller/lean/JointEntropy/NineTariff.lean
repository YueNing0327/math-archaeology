import JointEntropy.DecFinish

/-! The nine-dimensional dual. The piecewise compensation used in
dimension ten is deliberately absent: displacements will instead be
paired at different heights on the same labelled row. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Nine

def C (a : ℝ) := 7*((1+a)*Real.log (1+a)-a)
def E (a : ℝ) := 4.8/0.25^2*((1-0.25*a)*Real.log (1-0.25*a)+0.25*a)
def T (a : ℝ) := (C a-E a)/a
def Q (a : ℝ) := (1-0.25*a)/4.8
def rate (q t : ℝ) :=
  min q ((1-Real.exp (-(0.25/4.8)*max (t-T q) 0))/0.25)
def B (q t : ℝ) := rate q t*(t-T q)-E (rate q t)
def price (q u : ℝ) := 1+u+positivePrice 1.506 u-B q (-u)
def admissible (q : ℝ) := q ∈ Icc (0.505:ℝ) 0.506
abbrev grad := Ten.grad
def root (v : ℝ) := (2/v)^(1/(7:ℝ))
def Contact (p v : ℝ) := v ∈ Icc (0.114:ℝ) 0.1142 ∧ grad p v = root v
def time (v : ℝ) := -Real.log v + min (Real.log 2) ((1/6)*(1-v)/v)
def governs (q p : ℝ) := admissible q ∧ ∀ v ∈ Ioc (0:ℝ) 1,
  heightFactor p v ≤ time v + B q (time v)

end JointEntropy.Nine
