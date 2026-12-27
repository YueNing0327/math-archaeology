import JointEntropy.MergeMean
import JointEntropy.Critical
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Approximate the stable mixture by *finite* products of the Pareto
law. Every sample has positive coefficients. No Poisson process, no
normalization by an infinite moment, and no interchange of min and mean. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Teichmuller.Mix
variable {n N : ℕ}

def wave (u : ℝ) := 1 - Real.exp (-u)
def kernel (a θ t : ℝ) := wave (t^θ) * t^(-a-1)
def tail (a z : ℝ) := ∫ t in Ioi z, kernel a 1 t
def factor (θ : ℝ) := θ * tail θ 0
def moment (a θ : ℝ) := ∫ t in Ioi (0:ℝ), kernel a θ t
def pareto (θ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (1:ℝ))).withDensity (fun x => ENNReal.ofReal (θ*x^(-θ-1)))
def gap (θ z : ℝ) := ∫ x, wave (z * max x 1) ∂pareto θ
def rate (θ : ℝ) (N : ℕ) := (N:ℝ)^(-(1/θ))
abbrev Draw (n N : ℕ) := Fin n → Fin N → ℝ
def law (θ : ℝ) (n N : ℕ) : Measure (Draw n N) :=
  Measure.pi fun _ => Measure.pi fun _ => pareto θ
def block (θ : ℝ) (N : ℕ) (x : Fin N → ℝ) :=
  rate θ N * ∑ i, max (x i) 1
def total (θ : ℝ) (v : Point n) (ω : Draw n N) :=
  ∑ j, v j * block θ N (ω j)
def power (θ : ℝ) (v : Point n) := ∑ j, (v j)^θ
def residual (θ : ℝ) (N : ℕ) (v : Point n) (t : ℝ) :=
  1 - ∏ j, (1 - gap θ (rate θ N * (t*v j)))^N
def costFactor (a θ : ℝ) := (factor θ)^(a/θ) * moment a θ / moment a 1
def drawTable (p q : ℝ) (a : Table n) (ω : Draw n N) : Table n :=
  fun i j => (a i j)^(q/p) * block (p/q) N (ω j)
def flowPay (a : Table n) (p : ℝ) (s : Point n) (E : Region n) (i : Fin n) :=
  rowMean (scaledTable a p s) p i -
    (∫ x, weight a p i x ∂(E.derivative i).totalVariation) / volume.real E.carrier
def motion (Q : Table n) (v : Point n) (i : Fin n) := ∑ j, Q i j * (v j - v i)
def gain (a : Table n) (p : ℝ) (s v : Point n) (E : Region n) (i : Fin n) :=
  flowPay a p s E i + motion (marginal (scaledTable a p s) p) v i
def reprice (a : Table n) (p : ℝ) (u : Point n) : Table n :=
  fun i j => (u i)^p * a i j

end Teichmuller.Mix
