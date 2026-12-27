import Fawzi.BHoles
import Fawzi.BGT
import Fawzi.BDetDegree
import Fawzi.BPaths

/-! # Counting maximal supports by a sum of minors of Pascal's matrix -/

namespace Fawzi.B

theorem pathRows_card_chooseDetSum (q r : ℕ) :
    (Nat.card {u : ℕ → Finset ℕ // PathRows q (q+r) u} : ℝ) = chooseDetSum r (q+r) := by
  rw [pathRows_card]
  exact gtCount_sum_det (q+r) r

theorem maximal_card_chooseDetSum (q r : ℕ) :
    (Nat.card {s : Finset (Cell (q+r)) // Standard q s ∧
      s.card = (q+r)*(q+r+1)/2-r*(r+1)/2} : ℝ) = chooseDetSum r (q+r) := by
  rw [Nat.card_congr (maximalEquivPathRows q r)]
  exact pathRows_card_chooseDetSum q r

theorem maximal_card_chooseDetSum_of_le {q m : ℕ} (h : q ≤ m) :
    (Nat.card {s : Finset (Cell m) // Standard q s ∧
      s.card = m*(m+1)/2-(m-q)*(m-q+1)/2} : ℝ) = chooseDetSum (m-q) m := by
  have hd := maximal_card_chooseDetSum q (m-q)
  rw [Nat.add_sub_of_le h] at hd
  exact hd

end Fawzi.B

