import JointEntropy.SeptFinish
import JointEntropy.ThreeFinish
import JointEntropy.QuartRange
import JointEntropy.PentRange
import JointEntropy.HexRange

/-! Precisely the outstanding endpoint cases. The equivalence below
is not a proof of the left side. -/
namespace Teichmuller

theorem remaining_bounds :
    pStar 4 ∈ Set.Ico (7.140:ℝ) 13.1 ∧
    pStar 5 ∈ Set.Ico (7.140:ℝ) 9.411 ∧
    pStar 6 ∈ Set.Ico (7.140:ℝ) 7.916331 := by
  obtain ⟨h₄,h₄'⟩ := bounds_to_seven (n := 4) (by decide) (by decide)
  obtain ⟨h₅,h₅'⟩ := bounds_to_seven (n := 5) (by decide) (by decide)
  obtain ⟨h₆,h₆'⟩ := bounds_to_seven (n := 6) (by decide) (by decide)
  exact ⟨⟨sept_range.1.trans h₄,h₄'.trans_lt four_upper⟩,
    ⟨sept_range.1.trans h₅,h₅'.trans_lt five_upper⟩,⟨sept_range.1.trans h₆,h₆'.trans_lt six_upper⟩⟩

theorem all_iff_three_endpoints :
    AllDimensions ↔ BoxWins 4 (R 4) ∧ BoxWins 5 (R 5) ∧ BoxWins 6 (R 6) := by
  constructor
  · intro h
    exact ⟨(h 4 (by decide)).2.1.1.2,(h 5 (by decide)).2.1.1.2,(h 6 (by decide)).2.1.1.2⟩
  rintro ⟨h₄,h₅,h₆⟩ n hn
  rcases le_or_gt 7 n with h|h
  · exact sharp_from_seven h
  interval_cases n
  · exact sharp_three
  · exact (sharp_iff_endpoint hn).mpr h₄
  · exact (sharp_iff_endpoint hn).mpr h₅
  · exact (sharp_iff_endpoint hn).mpr h₆

end Teichmuller
