import JointEntropy.PentCreditAssemble
import JointEntropy.PentCreditCells

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

variable {h w q j u γ β B : ℝ}
theorem Envelope.pay (e : Envelope h w q j u γ) (c : Choice u β B) : Paid γ h w q j β B :=
  e.assemble c cover_root0 cover_root1 cover_root2 cover_root3 cover_root4
theorem Envelope.first (e : Envelope h w q j u γ) : Paid γ h w q j 0 (0.85*u) :=
  e.pay (.inl ⟨rfl,rfl⟩)
theorem Envelope.second (e : Envelope h w q j u γ) (hu : 0.79 ≤ u) : Paid γ h w q j 0 0.883 :=
  e.pay (.inr (.inl ⟨hu,rfl,rfl⟩))
theorem Envelope.third (e : Envelope h w q j u γ) (hu : u ∈ Icc (0.36:ℝ) 0.61) :
    Paid γ h w q j ((1.001-u)/0.641) (0.882*(1-(1.001-u)/0.641)) :=
  e.pay (.inr (.inr (.inl ⟨hu,rfl,rfl⟩)))
theorem Envelope.fourth (e : Envelope h w q j u γ) (hu : u ∈ Icc (0.61:ℝ) 0.79) :
    Paid γ h w q j ((1.001-u)/0.883) (u-0.118) :=
  e.pay (.inr (.inr (.inr ⟨hu,rfl,rfl⟩)))
end JointEntropy.PentCredit
