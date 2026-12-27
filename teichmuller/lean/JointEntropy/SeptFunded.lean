import JointEntropy.SeptDefs

namespace JointEntropy.Sept
open Grid.Adaptive

def Funded (p z b : ℝ) : Prop :=
  ∃ η L N : ℝ, 0 ≤ η ∧
    0 < 1-1.776*midShortH p z ∧ 0 ≤ D₀ plan η p z ∧ 0 ≤ S plan η p z ∧
    0 < L ∧ L ≤ 1-9/8*1.776*midShortH p z ∧ 0 < N ∧ N ≤ L-0.90*H₂ plan η p z ∧
    BudgetTest (1-1.776*midShortH p z) (D₀ plan η p z) (S plan η p z) L N b

end JointEntropy.Sept
