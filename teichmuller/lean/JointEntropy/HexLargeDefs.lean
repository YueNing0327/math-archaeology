import JointEntropy.HexKernelDefs
import JointEntropy.HexZero
import JointEntropy.HexPrice

/-! Six-large notation: column occupancy, the two prices at a bad
row, and the exact loss multiplier for the selected kernel. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Hex

def ρ : ℝ := rate 0.157
def boostPrice (b md mg t : ℝ) :=
  (1-b)*max (positivePrice 2.0472 t) mg + b*max (positivePrice 2.0472 t) md
def retained (f : ℝ) := cutPsi 2.0472 f + f*sixNegative (Real.log f)
def original (b md mg l v : ℝ) :=
  let ξ := -Real.log l + 2*Real.log 2*(v/l)
  psi l - l*(if 0 < v then boostPrice b md mg ξ else positivePrice 2.0472 ξ)
    - 2*Real.log 2*v
def bonus (b md mg s u : ℝ) :=
  b*((1-b)*mg*(1-s)*u+b*md*(u*(1-u)))
def extra (b md mg R : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let ν := (volume : Measure ℝ).restrict U
  let v := fun y => height 0.157 (I y)
  ∫ x in Ioo 0 R, bonus b md mg (occ (goodLaw ν v) (rows I) x) (occ (badLaw ν v) (rows I) x)

def factor (old : Bool) (p ξ : ℝ) :=
  if old then (1-Grid.disc p ξ)/Grid.gamma p else 1

def quota (L N b : ℝ) := min (L*(1-b)) N
def credit (L N k b : ℝ) := min (-2*k*Real.log b) (quota L N b/ρ)

def Modes (md mg : ℝ) : Prop :=
  (md = mg ∧ mg ∈ Icc (0:ℝ) 0.32) ∨ (md = 0 ∧ mg ∈ Icc (0:ℝ) 0.115)

structure RowCheck (b h D s J e g md mg : ℝ) : Prop where
  hb : b ∈ Ioc (0:ℝ) 1
  hh : 0 ≤ h
  ha : 0 < 1-2.0472*h
  hD : D ∈ Icc (0:ℝ) 1
  hm : Modes md mg
  he : e ∈ Icc 0 (2.0472*(1-h))
  hg : g ∈ Icc (0:ℝ) (1/2)
  paid : b*g ≤ (1-h)*(1-Real.exp (-(b*e/(2.0472*(1-h)))))
  zero : (1-b)*mg+b*md+e*(1-b) ≤ (1-2.0472*h)*Real.log (1+D*b/(1-2.0472*h))
  full : demand 2.0472 (1-h) (D*b+(1-b)*g) ≤ s+J
  half : 2*md+demand 1 (1-h) (D*b+(1-b)*g) ≤ s+J

def rowNet (b h s J e md mg l v : ℝ) :=
  original b md mg l v - h*retained (l-v)+(s+J)*v-e*(1-b)*(l-2*v)

def badNet (b h s J e md mg l v : ℝ) :=
  psi l - l*boostPrice b md mg (-Real.log l+2*Real.log 2*(v/l)) -
    2*Real.log 2*v - h*retained (l-v)+(s+J)*v-e*(1-b)*(l-2*v)

end JointEntropy.Hex
