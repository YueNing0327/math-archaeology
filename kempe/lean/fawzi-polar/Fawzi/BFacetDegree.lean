import Fawzi.BHilbertCount
import Fawzi.BPathBound
import Fawzi.BDimension

/-! Largest standard supports determine the leading coefficient. -/
namespace Fawzi.B

theorem standardHilbert_natDegree_of_rank (q r : ℕ) :
    (standardHilbert (q+r) q).natDegree ≤
      (q+r)*(q+r+1)/2 - r*(r+1)/2 - 1 := by
  apply standardHilbert_natDegree
  intro s hs
  simpa only [Nat.add_sub_cancel_left] using hs.card_le

theorem standardHilbert_coeff_of_rank (q r : ℕ)
    (hn : 0 < (q+r)*(q+r+1)/2 - r*(r+1)/2) :
    (standardHilbert (q+r) q).coeff ((q+r)*(q+r+1)/2 - r*(r+1)/2 - 1) =
      (Nat.card {s : Finset (Cell (q+r)) // Standard q s ∧
        s.card = (q+r)*(q+r+1)/2 - r*(r+1)/2} : ℝ) /
          ((q+r)*(q+r+1)/2 - r*(r+1)/2 - 1).factorial := by
  apply standardHilbert_coeff hn
  intro s hs
  simpa only [Nat.add_sub_cancel_left] using hs.card_le

theorem Standard.card_le_pencil {m h : ℕ} (h0 : 0 < h) (hm : 2*h < m)
    {s : Finset (Cell m)} (hs : Standard (2*h) s) :
    s.card ≤ Fintype.card (PencilIndex m h) := by
  rw [pencilIndex_card (r := m - 2*h) (by omega) h0]
  exact hs.card_le

end Fawzi.B
