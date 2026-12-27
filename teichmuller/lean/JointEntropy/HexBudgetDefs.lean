import JointEntropy.HexAllocation
import JointEntropy.HexKernelPay

/-! The scalar target for the high relative-price regime. All
parameters here are real numbers, never regions or grid functions. -/
noncomputable section
namespace JointEntropy.Hex
open Set
open Grid.Refined (plan capAt lossRate)

def room (p z : ℝ) := 1-(1+ρ)*2.0472*midShortH p z
def weight (old : Bool) (η p z : ℝ) :=
  lossRate plan p z * factor old p (capAt plan η p z)
def wideD (η p z : ℝ) := Grid.Adaptive.D₀ plan η p z
def wideS (η p z : ℝ) := Grid.Adaptive.S plan η p z

def Large (p z b : ℝ) : Prop :=
  ∃ (η : ℝ) (old : Bool) (Q C d m P J e g md mg : ℝ), 0 ≤ η ∧ Triple old Q C d ∧
    (Q = 0 ∨ capAt plan η p z ≤ Q) ∧ m ∈ Icc (0:ℝ) 0.30 ∧
    Allocation b (room p z) P (weight old η p z*(C-d*m)) (weight old η p z*m) md mg J e ∧
    RowCheck b (midShortH p z) (wideD η p z) (wideS η p z) J e g md mg

theorem cap_nonneg {η p z : ℝ} (hη : 0 ≤ η) (hz : 0 < z) :
    0 ≤ capAt plan η p z :=
  div_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg (mul_nonneg hη plan.pos.le) _)

theorem loss_rate_nonneg {p z : ℝ} (hz : 0 < z) : 0 ≤ lossRate plan p z := by
  unfold lossRate midShortQ midShortR plan
  positivity

theorem weight_nonneg (old : Bool) {η p z : ℝ} (hp : 1 < p) (hz : 0 < z) (hη : 0 ≤ η) :
    0 ≤ weight old η p z :=
  mul_nonneg (loss_rate_nonneg hz) (factor_nonneg old hp (cap_nonneg hη hz))

end JointEntropy.Hex
