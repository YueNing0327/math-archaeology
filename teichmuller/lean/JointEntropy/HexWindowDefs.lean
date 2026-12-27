import JointEntropy.HexBudgetDefs

noncomputable section
namespace JointEntropy.Hex
open Set

def crest (F a D g k l r : ℝ) :=
  if F*(1+a) ≤ 2*k then r else peak F a D g k l r

def Branch (F a D s L N k g l r : ℝ) : Prop :=
  logBranch F a D g k (crest F a D g k l r) ≤ s ∧
    (g = 0 → demand F a (D*l)-L/ρ*(1-l) ≤ s ∧
      demand F a (D*r)-L/ρ*(1-r) ≤ s ∧ demand F a (D*l)-N/ρ ≤ s)

structure Window (a a₀ D s L N k md mg e g l r : ℝ) : Prop where
  ha : 0 < a
  h₀ : 0 < a₀
  hD : 0 < D
  hL : 0 < L
  hN : 0 < N
  hk : 0 < k
  hl : 0 ≤ l
  hr : r ≤ 1
  modes : Modes md mg
  gain : k ≤ L ∨ (0 < l ∧ (k-L)*(-Real.log l) ≤ mg*(1-l))
  he : e ∈ Icc 0 (2.0472*a)
  hg : g ∈ Icc (0:ℝ) (1/2)
  paid : r*g ≤ a*(1-Real.exp (-(r*e/(2.0472*a))))
  zero : (1-l)*mg+l*md+e*(1-l) ≤ a₀*Real.log (1+D*l/a₀)
  pool : (e = 0 ∧ g = 0) ∨
    (0 < l ∧ l < 1 ∧ e ≤ (min L (N/(1-l))+2*ρ*k*Real.log l/(1-l))/(1+2*ρ))
  full : Branch 2.0472 a D s L N k g l r
  half : md = 0 ∨ Branch 1 a D (s-2*md) L N k g l r

structure Backing (p z l a a₀ D s L N md : ℝ) : Prop where
  price : ∃ (η : ℝ) (old : Bool) (Q C d : ℝ), 0 ≤ η ∧ Triple old Q C d ∧
    (Q = 0 ∨ Grid.Refined.capAt Grid.Refined.plan η p z ≤ Q) ∧
    D ≤ wideD η p z ∧ wideD η p z ≤ 1 ∧ s ≤ wideS η p z ∧
    N ≤ L-C*weight old η p z+d*min (0.30*weight old η p z) (l*md)
  hh : 0 ≤ midShortH p z
  ha : a ≤ 1-midShortH p z
  h₀ : a₀ ≤ 1-2.0472*midShortH p z
  hL : L ≤ room p z

end JointEntropy.Hex
