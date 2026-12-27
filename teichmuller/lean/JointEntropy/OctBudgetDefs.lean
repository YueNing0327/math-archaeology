import JointEntropy.NineBudgetDefs
import JointEntropy.OctRate

/-! Eight dimensions. The chord correction is charged in claim, not J.
For tall sheets we spend the minimum of the two available overlap credits. -/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Oct

def rho : ℝ := 1/(12*Real.log 2)
def A₀ : ℝ := 12*Real.log 2
def gross (p z : ℝ) := (1+z^p/(0.695*11.63:ℝ)^p)^(-midShortGamma p)
def H₁ (p z : ℝ) := midShortH p z
def H₂ (p z : ℝ) := 0.55*11.63*(1-gross p z)/(midShortGamma p*midShortQ p z)
def S (p z : ℝ) := (0.55*11.63*gross p z-midShortR p z)/midShortQ p z
def D (p z : ℝ) :=
  0.45*(1+1/z^p)^midShortGamma p +
    0.55*((1+1/z^p)/(1+(0.695*11.63/z)^p))^midShortGamma p
def J (p z : ℝ) :=
  H₁ p z*(1+1/6+1.86*0.613) + 5.70*H₂ p z

def U (h x : ℝ) := (1-h+h*x)*Real.exp (2*Real.log 2*x)
def W (h x : ℝ) := 1.613*(1-h+h*x)/x
def extraKnee (h x : ℝ) :=
  1.613*h*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x
def claim (p z x : ℝ) := S p z - J p z - 0.006*H₁ p z - H₁ p z*0.27*min (1/x) A₀ - extraKnee (H₁ p z) x

def Endpoint (p z b x : ℝ) : Prop :=
  let h := H₁ p z
  max 0 (W h x * Real.log (U h x / ((1-h)+D p z*b)) -
    (1-h)*cap rho b) ≤ claim p z x

def Small (p z b : ℝ) : Prop :=
  0 < 1-H₁ p z ∧ Endpoint p z b rho ∧ Endpoint p z b (1/2)

def Large (p z b : ℝ) : Prop :=
  let a := 1-1.613*H₁ p z
  let L := 1-9/8*1.613*H₁ p z
  let N := L - 0.89*H₂ p z
  0 < a ∧ 0 < N ∧
    max 0 (demand 1.613 a (D p z*b) - L*cap rho b) ≤ S p z ∧
    demand 1.613 a 0 - A₀*N ≤ S p z

def Budget (p : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ b ∈ Ioc (0:ℝ) 1,
    (z ≤ 2.5 → Small p z b) ∧ (2.5 ≤ z → Large p z b)

def rowCost (p z b l v : ℝ) :=
  deleteRow 0.613 (H₁ p z) (S p z-J p z+(1-H₁ p z)*cap rho b) l v -
    0.27*H₁ p z*min l (A₀*v)

end JointEntropy.Oct


