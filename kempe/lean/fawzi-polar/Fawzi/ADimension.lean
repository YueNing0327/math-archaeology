import Fawzi.APencilDefs
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-! Count actual parameters, not the two coordinates of the contact chart. -/
namespace Fawzi.A

theorem card_HCoord {a : ℕ} (ha : 0 < a) :
    Fintype.card (HCoord a) = 10*a^2-a := by
  have h₂ : Fintype.card (RightIdx a) + 1 = 4*a := by
    simp only [RightIdx, LeftIdx, Fintype.card_sum, Fintype.card_fin]
    omega
  have h₁ : Fintype.card (LeftIdx a) = 2*a := by
    simp [LeftIdx, two_mul]
  have e₁ : (2*a+1)*(2*a) = 2*(2*a^2+a) := by ring
  have e₂ : 4*a*(4*a-1) + 4*a = 2*(8*a^2) := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
    ring
  rw [Fintype.card_sum, Sym2.card, Sym2.card, h₁, h₂,
    Nat.choose_two_right, Nat.choose_two_right, Nat.add_sub_cancel, e₁]
  omega

theorem card_origCoord {a : ℕ} (ha : 0 < a) :
    Fintype.card (OrigCoord a) = 10*a^2-a+3 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_HCoord ha, Nat.add_comm]

theorem card_intCoord {a : ℕ} (ha : 0 < a) :
    Fintype.card (IntCoord a) = 10*a^2-a+1 := by
  rw [Fintype.card_sum, Fintype.card_unit, card_HCoord ha, Nat.add_comm]

end Fawzi.A
