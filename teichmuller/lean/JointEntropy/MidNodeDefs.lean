import JointEntropy.Layer

/-! Normal-direction intermediate interval of unified_mid.md §1. On this
interval the shifted quadratic is on its unsaturated branch. The second
coefficient k is 1/b for a finite group and 0 for the unbounded group. -/
noncomputable section

namespace JointEntropy

def midTime (v : ℝ) := -Real.log v + 0.173*(1-v)/v

def midD (t : ℝ) := (0.153/2)*(t-0.21)^2

def midQ (k t : ℝ) := k*t^2/2

def MidNodes (P : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, 19 ≤ j → j ≤ 50 →
    0.004 < ((j:ℝ)/100) *
      (midTime ((j:ℝ)/100) + Q (midTime ((j:ℝ)/100))) - kernel P ((j:ℝ)/100)

end JointEntropy
