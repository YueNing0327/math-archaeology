import JointEntropy.BudgetDefs
import JointEntropy.Price

namespace JointEntropy

/-- A point of the large-height scalar test, before optimizing the split.
F is fixed by the seven-dimensional price, not by the cell. -/
def BudgetTest (a D s L N b : ℝ) : Prop :=
  let ρ := rate (1/6)
  let P := min (L*(1-b)) N
  let J := min (-2*L*Real.log b) (P/ρ)
  ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1.776*a ∧ e*(1-b) ≤ (P-ρ*J)/(1+2*ρ) ∧
    e*(1-b) ≤ a*Real.log (1+D*b/a) ∧
    demand 1.776 a (D*b+(1-b)*refund 1.776 a e) ≤ s+J

end JointEntropy
