import JointEntropy.SeptTariff
import JointEntropy.AdaptiveDefs
import JointEntropy.Window

/-! Seven dimensions. The breakpoint for direct pairing is 1/(1+A₀),
not the reciprocal used for bottom compression. -/
noncomputable section
open Set
namespace JointEntropy.Sept

def plan : Grid.Adaptive.Plan := ⟨0.70,11.14,by norm_num,by norm_num⟩
def chargePlan : Pairing.Plan := ⟨1/6,0.776,2,by norm_num,by norm_num,by norm_num⟩
def A₀ : ℝ := 12*Real.log 2
def knee : ℝ := 1/(1+A₀)
def V (y : ℝ) := 1+0.86*Real.exp (-y)
def drop (y : ℝ) := 1.86*0.776-y-Real.exp (-y)*V y*max 0 (0.776-(y+1.86-V y)/3.32)
def moveFee (l v : ℝ) :=
  min (3.334*v) (0.112*v+(3.334-0.112)/(A₀-1)*(l-2*v))
def premium (ξ : ℝ) :=
  1+ξ+(1+1/6+1.86*0.776)+positivePrice 1.776 (ξ-Real.log 2)
def fee (ξ l v : ℝ) := v*premium ξ + moveFee l v
def Fine (l : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ {z x y a b : ℝ}, Pairing.Pair (1/6) z x y a b →
    x*(deriv f a-l)-Real.exp (-z)*y*(deriv f b-l) ≤ l*(z+drop z)

def h (p z : ℝ) := midShortH p z
def s (p z : ℝ) := 0.70*11.14*(1+1/z^p)^midShortGamma p/z-1/z^p
def D (p z : ℝ) := 0.30*(1+1/z^p)^midShortGamma p
def jCost (p z x j : ℝ) :=
  h p z*(1+1/6+1.86*0.776+j+0.025+
    1.776*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x)

def Endpoint (p z b x j : ℝ) : Prop :=
  let a := 1-h p z
  let m := a+h p z*x
  let E := Real.exp (2*Real.log 2*x)
  let W := 1.776*m/x
  let K := 1.776/(x*E)
  let X := a+D p z*b
  let c := cap (1/A₀) b
  max 0 (max (W-K*X-a*c) (W*Real.log (m*E/X)-a*c-0.20*h p z)) ≤ s p z-jCost p z x j

def Small (p z b : ℝ) : Prop :=
  0 < 1-h p z ∧ Endpoint p z b knee 3.334 ∧ Endpoint p z b (1/2) 0.112

def rowCost (p z b l v : ℝ) :=
  let ξ := -Real.log l+2*Real.log 2*(v/l)
  let a := 1-h p z
  psi l - h p z*psi (l-v) - a*l*positivePrice 1.776 ξ -
    h p z*v*positivePrice 1.776 (ξ-Real.log 2) -
    0.776*h p z*(l-v)*(Real.log (1-v/l)+2*Real.log 2*(v/l)) +
    (s p z-2*Real.log 2-h p z*(1+1/6+1.86*0.776)+a*cap (1/A₀) b)*v - h p z*moveFee l v

end JointEntropy.Sept
