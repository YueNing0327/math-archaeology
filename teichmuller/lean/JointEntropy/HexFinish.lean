import JointEntropy.HexEvalWindow
import JointEntropy.HexLargeFinish

/-! Six dimensions: no sheet assumption, height restriction, mesh
restriction, or parameter table assumption. -/
open JointEntropy Set
namespace Teichmuller

theorem sharp_six : SharpIn 6 :=
  sharp_six_of_short (Hex.Eval.Check.short_window six_range)

theorem sharp_from_six {n : ℕ} (hn : 6 ≤ n) : SharpIn n := by
  rcases hn.eq_or_lt with h|h
  · exact h ▸ sharp_six
  exact sharp_from_seven h

theorem pStar_eq_R_from_six {n : ℕ} (hn : 6 ≤ n) : pStar n = R n :=
  (sharp_from_six hn).2.2.1

theorem wins_at_six {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6) : BoxWins n (R 6) :=
  wins_of_six_sheets hn hn' (Hex.sheet_of_windows
    ⟨by linarith only [six_range.1],by linarith only [six_range.2]⟩
    (Hex.Eval.Check.short_window six_range) (Hex.high_window six_range))

theorem wins_to_six {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6) {p : ℝ}
    (hp : p ∈ Icc 1 (R 6)) : BoxWins n p :=
  boxWins_down hn hp.1 hp.2 (wins_at_six hn hn')

theorem bounds_to_six {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6) :
    R 6 ≤ pStar n ∧ pStar n ≤ R n :=
  ⟨(boxWins_iff_le_pStar hn (rect_greatest (by decide : 3 ≤ 6)).1.1).mp
    (wins_at_six hn hn'), (pStar_bounds hn).2.1⟩

theorem remaining_pair_bounds :
    pStar 4 ∈ Ico (7.91633:ℝ) 13.1 ∧ pStar 5 ∈ Ico (7.91633:ℝ) 9.411 := by
  obtain ⟨h₄,h₄'⟩ := bounds_to_six (n := 4) (by decide) (by decide)
  obtain ⟨h₅,h₅'⟩ := bounds_to_six (n := 5) (by decide) (by decide)
  exact ⟨⟨six_range.1.trans h₄,h₄'.trans_lt four_upper⟩,
    ⟨six_range.1.trans h₅,h₅'.trans_lt five_upper⟩⟩

theorem all_iff_two_endpoints :
    AllDimensions ↔ BoxWins 4 (R 4) ∧ BoxWins 5 (R 5) := by
  rw [all_iff_three_endpoints]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sharp_six.2.1.1.2⟩⟩

end Teichmuller
