import JointEntropy.HexDefs
import JointEntropy.HexPrice
import JointEntropy.SixAbsorb
import JointEntropy.RefinedDefs

/-! Small-height comparison for a single labelled block.
The original transverse defect is paid once, over the actual set of
rows which are not initial intervals. -/
noncomputable section
namespace JointEntropy.Hex
open Real Set

def chargePlan : Pairing.Plan := ⟨0.157,1.0472,2,by norm_num,by norm_num,by norm_num⟩
def shift (y u : ℝ) := y+(1+0.157+u)-(1+exp (-y)*(0.157+u))
def Fine (l : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ {u y Y a b e : ℝ}, u ∈ Icc 0 (log 2) → 0 ≤ y → y ≤ Y → b-a=shift y u →
    e ∈ Icc 0 (log 2+0.157) → 0 ≤ 1+0.157+u+Y-(b-a)-e →
    (1+0.157+u-e)*(deriv f a-l) -
      exp (-Y)*(1+0.157+u+Y-(b-a)-e)*(deriv f b-l) ≤ l*(Y+sixD u y (shift y u))

def H₁ (p z : ℝ) := sixH (z^p) (1-1/p)
def X (p z : ℝ) := (1+1/z^p)^(1-1/p)
def S (p z : ℝ) := 0.65*11.70*X p z/z-1/z^p
def D (p z : ℝ) := (1-0.65)*X p z
def g (p z : ℝ) := (1-H₁ p z)/H₁ p z
def Cb (b : ℝ) := min (2*Real.log 2/0.157*(1-b)) (-2*Real.log b)

def allow (p z b ξ l v : ℝ) :=
  (S p z/H₁ p z+g p z*Cb b)*v + g p z*(1-l*(1+ξ+positivePrice 2.0472 ξ)) +
    D p z/H₁ p z*b - 2.0472*(l-v)*prefixGap l v

def Energy (p z b : ℝ) : Prop :=
  ∀ {n u y ℓ k : ℝ}, n ∈ Icc (0:ℝ) 9 → n ≤ k-1 →
    u ∈ Icc 0 (log 2) → 0 ≤ y → ℓ ∈ Ioc (0:ℝ) 1 → y ≤ -log ℓ → 2 ≤ k → ∀ ξ : ℝ,
    sixEnergy sixNegative n u (-log ℓ+u-ξ) (shift y u) ξ k y (g p z)
      (S p z/H₁ p z) (D p z/H₁ p z) b (Cb b) (max 0 (ℓ*u/b-0.157)) ≤ 0

theorem energy_tail {p z b : ℝ} (hp : p ∈ Icc (7:ℝ) 8) (hz : z ∈ Ioc (0:ℝ) 0.75)
    (hb : b ∈ Ioc (0:ℝ) 1) : Energy p z b :=
  fun hn _ hu hy hl _ hk ξ =>
    (six_small sixNegative_mono sixNegative_nonneg hp hz hn hu hy hl hb hk ξ).le

end JointEntropy.Hex
