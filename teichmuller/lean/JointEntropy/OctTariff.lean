import JointEntropy.DecFinish

/-! Dimension eight: true contact slope, with a separate price cap. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Oct

def C (a : ℝ) := 6*((1+a)*Real.log (1+a)-a)
def E (a : ℝ) := 4.12/0.10^2*((1-0.10*a)*Real.log (1-0.10*a)+0.10*a)
def T (a : ℝ) := (C a-E a)/a
def Q (a : ℝ) := (1-0.10*a)/4.12
def rate (q t : ℝ) :=
  min q ((1-Real.exp (-(0.10/4.12)*max (t-T q) 0))/0.10)
def B (q t : ℝ) := rate q t*(t-T q)-E (rate q t)
def price (q u : ℝ) := 1+u+positivePrice 1.613 u-B q (-u)
def admissible (q : ℝ) := q ∈ Icc (0.611:ℝ) 0.612
abbrev grad := Ten.grad
def root (v : ℝ) := (2/v)^(1/(6:ℝ))
def Contact (p v : ℝ) := v ∈ Icc (0.114:ℝ) 0.1142 ∧ grad p v = root v
def time (v : ℝ) := -Real.log v + min (Real.log 2) ((1/6)*(1-v)/v)
def governs (q p : ℝ) := admissible q ∧ ∀ v ∈ Ioc (0:ℝ) 1,
  heightFactor p v ≤ time v + B q (time v)

end JointEntropy.Oct


