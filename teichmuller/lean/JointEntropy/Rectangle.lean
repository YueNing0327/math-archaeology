import JointEntropy.Layer

/-! The scalar test is defined independently of the perimeter problem. -/
noncomputable section
namespace Teichmuller

/-- m = n-1 free coordinates on the selected face. -/
def rectCap (n : ℕ) (v : ℝ) : ℝ :=
  let m := (n : ℝ) - 1
  if v ≤ (2:ℝ)^(2-m) then m*((4/v)^(1/m)-1)-1
  else (m-1)*((2/v)^(1/(m-1))-1)

/-- Only strictly positive widths; the zero-width limit is not a test. -/
def RectTest (n : ℕ) (p : ℝ) : Prop :=
  1 ≤ p ∧ ∀ v ∈ Set.Ioc (0:ℝ) 1, JointEntropy.heightFactor p v ≤ rectCap n v

def R (n : ℕ) : ℝ := sSup {p : ℝ | RectTest n p}

end Teichmuller
