import JointEntropy.MinAxisFinish

/-! The stationary part, and only that part, uses the positional
triangle. This closes the original unfiltered four-dimensional endpoint. -/
namespace Teichmuller

theorem sharp_four : SharpIn 4 := by
  have hp : 1 < R 4 := by linarith only [(rect_bounds (show 3 ≤ 4 by decide)).1]
  exact sharp_four_of_triangle (JointEntropy.Grid.MinAxis.triangle ⟨hp,four_upper.le⟩)

theorem pStar_four : pStar 4 = R 4 := sharp_four.2.2.1

theorem sharp_except_five {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 5) : SharpIn n := by
  rcases le_or_gt 6 n with h|h
  · exact sharp_from_six h
  interval_cases n
  · exact sharp_three
  · exact sharp_four
  · contradiction

theorem all_iff_five : AllDimensions ↔ BoxWins 5 (R 5) := by
  rw [all_iff_two_endpoints]
  exact ⟨And.right,fun h => ⟨sharp_four.2.1.1.2,h⟩⟩

end Teichmuller
