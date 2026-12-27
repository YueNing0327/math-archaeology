import JointEntropy.NineBudgetDefs

/-! Auxiliary scale for nine.md §3. Only x uses the product ηA;
the multiplier of the physical second height remains A. -/
noncomputable section
namespace JointEntropy.Nine.Tall

def gamma (p : ℝ) := 1 - 1/p
def x (p z : ℝ) := (0.77*12.24/z)^p
def tau (p z : ℝ) := (1/z)^p
def X (p z : ℝ) := (1+tau p z)^gamma p
def Y (p z : ℝ) := X p z / (1+x p z)^gamma p
def R (p z : ℝ) := (1+1/x p z)^(-gamma p)
def D (p z : ℝ) := 0.585*X p z + 0.415*Y p z
def h (p z : ℝ) := (X p z / z - tau p z)/gamma p
def h₂ (p z : ℝ) := 0.415*12.24*(1-R p z)*X p z/(gamma p*z)
def s (p z : ℝ) := 0.415*x p z*Y p z/0.77 - tau p z
def a (F p z : ℝ) := 1-F*h p z
def L (F p z : ℝ) := 1-9/8*F*h p z
def N (F p z : ℝ) := L F p z - 0.841*h₂ p z

end JointEntropy.Nine.Tall
end
