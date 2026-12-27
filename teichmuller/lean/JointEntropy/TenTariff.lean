import JointEntropy.SmallBounds

/-! ten-normal.md: the capped entropy dual, with all constants rational.
q is to be *constructed* using the true rectangular test, not set to a
floating-point approximation to the maximizer. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten

def C (a : ℝ) := 8*((1+a)*Real.log (1+a)-a)
def E (a : ℝ) := 3.125/1.58^2*((1-1.58*a)*Real.log (1-1.58*a)+1.58*a)
def T (a : ℝ) := (C a-E a)/a
def Q (a : ℝ) := (1-1.58*a)/3.125
def rate (q t : ℝ) :=
  min q ((1-Real.exp (-(1.58/3.125)*max (t-T q) 0))/1.58)
def B (q t : ℝ) := rate q t*(t-T q)-E (rate q t)
def price (q u : ℝ) := 1+u+positivePrice 1.431 u-B q (-u)
def admissible (q : ℝ) := q ∈ Icc (0.430:ℝ) 0.431
def grad (p v : ℝ) := (1-1/p)*(1-(1+p*v)*(1-v)^p)/v
def root (v : ℝ) := (2/v)^(1/(8:ℝ))
def Contact (p v : ℝ) := v ∈ Icc (0.1138:ℝ) 0.1142 ∧ grad p v = root v
def governs (q p : ℝ) := admissible q ∧ ∀ v ∈ Ioc (0:ℝ) 1,
  heightFactor p v ≤ terminalTime v + B q (terminalTime v)

end JointEntropy.Ten
