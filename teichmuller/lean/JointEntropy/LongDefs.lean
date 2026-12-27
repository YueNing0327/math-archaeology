import JointEntropy.Rectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace Teichmuller

def pole (p c z x : ℝ) : ℝ := (|z|^p + c*|x|^p)^(1/p)

def poleMean (p c u : ℝ) := ∫ t in (0:ℝ)..1, pole p c 1 (u*t)

def edgeRate (p c : ℝ) := pole p c 1 1 - poleMean p c 1

/-- Excess per unit volume of a mirrored rectangular step, before taking d → 0.
B is the dimensionless wall sum *minus* n, b the final width. -/
def stepExcess (p c v B b d : ℝ) :=
  (∫ x in (1-v)..1, pole p c (1+d) x - pole p c 1 x) / (v*d)
    - poleMean p c 1 + edgeRate p c * (B + 1 + d/b)

end Teichmuller
