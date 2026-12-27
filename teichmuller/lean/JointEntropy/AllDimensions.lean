import JointEntropy.PentZeroLate
import JointEntropy.PentZeroEarly

namespace Teichmuller
open JointEntropy Grid PentProjection

theorem all_dimensions : AllDimensions := by
  have hp : R 5 ∈ Set.Ioc (1:ℝ) 9.411 := ⟨by linarith only [five_lower],five_upper.le⟩
  exact all_of_zero_tail (Zero.early hp) (Zero.late hp)

theorem sharp_five : SharpIn 5 := all_dimensions 5 (by decide)

theorem pStar_eq_R {n : ℕ} (hn : 3 ≤ n) : pStar n = R n :=
  (all_dimensions n hn).2.2.1

theorem boxWins_iff_le_R {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    BoxWins n p ↔ p ≤ R n := (all_dimensions n hn).2.2.2.1 p hp

theorem defeat_above_R {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : R n < p) :
    Defeat n p := (all_dimensions n hn).2.2.2.2 p hp

end Teichmuller
