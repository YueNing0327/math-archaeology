import JointEntropy.HexGridDefs

noncomputable section
open Set
namespace JointEntropy.Hex

def saved (β T : ℝ) := sixNegative T - (max (sixNegativeSlope T-β) 0)^2/2
def rebate (β T u : ℝ) := max 0 (saved β T - β*u)
def Reserve : Prop :=
  ∀ β ξ : ℝ, β ∈ Ioc (0:ℝ) 1 →
    ξ ∈ Icc 0 (min (Real.log 2) (0.157*(1-β)/β)) →
    (1+ξ)*sixNegativeSlope (-Real.log β+ξ) ≤
      β-1-Real.log β + max 0 (saved β (-Real.log β+ξ))

end JointEntropy.Hex
