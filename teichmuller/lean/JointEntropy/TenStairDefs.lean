import JointEntropy.TenTariff

/-! The ten-dimensional compensation. The positive-part envelope uses
Q(0.431) = 0.1020864. The step function is an upper bound on the whole
interval, not an estimate based on finitely sampled test rows. -/
noncomputable section
namespace JointEntropy.Ten.Comp
open MeasureTheory Set

def midRequired (u : ℝ) : ℝ :=
  let w := 0.173 + u
  max 0 ((0.1020864*(1+w)^2 + (1+2*w)*0.431 - 1) / w^2)

def midStep : ℝ := 0.6932 / 64
def midNode (j : ℕ) : ℝ := j * midStep
def midSample (j : ℕ) : ℝ := midRequired (midNode (j+1))
def midPiece (j : ℕ) : Set ℝ := Ioc (midNode j) (midNode (j+1))

def midCurve (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 64, (midPiece j).indicator (fun _ => midSample j) u

def midMass : ℝ := ∫ u in Ioc 0 0.6932, midCurve u
def midIn : ℝ := ∫ u in Ioc 0 0.6932, (0.173+u) * midCurve u
def midOut : ℝ := ∫ u in Ioc 0 0.6932, (0.6932-u) * midCurve u

end JointEntropy.Ten.Comp

