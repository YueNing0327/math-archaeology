import JointEntropy.CrossShort
import JointEntropy.CrossHigh
import JointEntropy.CrossLong

/-! Numerical inputs of min-coordinate §§3–4 have been discharged.
This theorem is an estimate on the real scalar expression (9);
it does not itself establish the geometric comparison with that expression. -/
namespace JointEntropy.Cross
open Set

theorem short_line {b s z u m v e c : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hs : s ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) z) (hum : u ≤ m)
    (hv : 0 ≤ v) (he : 0 ≤ e) (hsum : s=m+v+e) (hc : c ∈ Icc (m+(z-u)) (1-v)) :
    shortCost b s z u m v e c + 0.70*min z b ≤ 0.85*b :=
  short_end high hb hs hz hu hum hv he hsum hc

end JointEntropy.Cross
