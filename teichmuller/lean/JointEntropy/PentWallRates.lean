import JointEntropy.PentProjectionTariff
noncomputable section
open Set Real
namespace JointEntropy.Grid.PentProjection
variable {L b s h p : ℝ}
def tau (L : ℝ) := if L ≤ 0.2 then (0.035:ℝ) else if L ≤ 0.4 then 0.055 else 0.08
def splitAt (opp : Bool) (L : ℝ) := if opp ∨ L ≤ 0.73 then tau L*L else 0.0292
def earlyRate (opp : Bool) (L b : ℝ) :=
  let T := splitAt opp L
  if opp ∨ L < 1 then min (0.6*T*log (L/T)/b) (0.6*(1-b/L)) else min (0.05/b) 0.59
def lateRate (opp : Bool) (L b : ℝ) :=
  let T := splitAt opp L
  let u := min L (b+T)
  if opp ∨ L ≤ 0.73 then 0.6*(lift 1 u - lift 1 L + log (L/u))
  else 0.6*log (0.73/min 0.73 (b+T))
end JointEntropy.Grid.PentProjection
