import JointEntropy.OctBudgetDefs

/-! Auxiliary scale for nine.md §3. Only x uses the product ηA;
the multiplier of the physical second height remains A. -/
noncomputable section
namespace JointEntropy.Oct.Tall

def gamma (p : ℝ) := 1 - 1/p
def x (p z : ℝ) := (0.695*11.63/z)^p
def tau (p z : ℝ) := (1/z)^p
def X (p z : ℝ) := (1+tau p z)^gamma p
def Y (p z : ℝ) := X p z / (1+x p z)^gamma p
def R (p z : ℝ) := (1+1/x p z)^(-gamma p)
def D (p z : ℝ) := 0.45*X p z + 0.55*Y p z
def h (p z : ℝ) := (X p z / z - tau p z)/gamma p
def h₂ (p z : ℝ) := 0.55*11.63*(1-R p z)*X p z/(gamma p*z)
def s (p z : ℝ) := 0.55*x p z*Y p z/0.695 - tau p z
def a (F p z : ℝ) := 1-F*h p z
def L (F p z : ℝ) := 1-9/8*F*h p z
def N (F p z : ℝ) := L F p z - 0.89*h₂ p z

end JointEntropy.Oct.Tall
end


