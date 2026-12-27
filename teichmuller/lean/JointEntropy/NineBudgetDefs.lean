import JointEntropy.NineTerminal
import JointEntropy.NineReserve
import JointEntropy.NineDualCycle
import JointEntropy.NineRateBudget
import JointEntropy.PairFinish
import JointEntropy.NineControlled

/-! Nine dimensions. The 1/6 displacement sets the *geometric* knee.
The physical second height has a different multiplier, 12.24. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Nine

def rho : ℝ := 1/(12*Real.log 2)
def A₀ : ℝ := 12*Real.log 2
def gross (p z : ℝ) := (1+z^p/(0.77*12.24:ℝ)^p)^(-midShortGamma p)
def H₁ (p z : ℝ) := midShortH p z
def H₂ (p z : ℝ) := 0.415*12.24*(1-gross p z)/(midShortGamma p*midShortQ p z)
def S (p z : ℝ) := (0.415*12.24*gross p z-midShortR p z)/midShortQ p z
def D (p z : ℝ) :=
  0.585*(1+1/z^p)^midShortGamma p +
    0.415*((1+1/z^p)/(1+(0.77*12.24/z)^p))^midShortGamma p
def J (p z : ℝ) :=
  H₁ p z*(1+1/6+1.86*0.506) + 5.42*H₂ p z

def U (h x : ℝ) := (1-h+h*x)*Real.exp (2*Real.log 2*x)
def W (h x : ℝ) := 1.506*(1-h+h*x)/x
def extraKnee (h x : ℝ) :=
  1.506*h*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x
def claim (p z x : ℝ) := S p z - J p z - H₁ p z*0.16*min (1/x) A₀ - extraKnee (H₁ p z) x

def Endpoint (p z b x : ℝ) : Prop :=
  let h := H₁ p z
  max 0 (W h x * Real.log (U h x / ((1-h)+D p z*b)) -
    (1-h)*cap rho b) ≤ claim p z x

def Small (p z b : ℝ) : Prop :=
  0 < 1-H₁ p z ∧ Endpoint p z b rho ∧ Endpoint p z b (1/2)

def Large (p z b : ℝ) : Prop :=
  let a := 1-1.506*H₁ p z
  let L := 1-9/8*1.506*H₁ p z
  let N := L - 0.841*H₂ p z
  0 < a ∧ 0 < N ∧ 0.841*H₂ p z < 0.65*L ∧
    max 0 (demand 1.506 a (D p z*b) - (if b ≤ 1/4 then N else L)*cap rho b) ≤ S p z

def Budget (p : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ b ∈ Ioc (0:ℝ) 1,
    (z ≤ 2.3 → Small p z b) ∧ (2.3 ≤ z → Large p z b)

def rowCost (p z b l v : ℝ) :=
  deleteRow 0.506 (H₁ p z) (S p z-J p z+(1-H₁ p z)*cap rho b) l v -
    0.16*H₁ p z*min l (A₀*v)

end JointEntropy.Nine
