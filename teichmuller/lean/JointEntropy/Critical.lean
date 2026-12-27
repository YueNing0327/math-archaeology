import JointEntropy.Linear
import JointEntropy.BoxClosed
import JointEntropy.MidRange

/-! Both exponents are attained; this does not identify them. -/
namespace Teichmuller

variable {n : ℕ} {p : ℝ}

theorem geometric_greatest (hn : 3 ≤ n) :
    IsGreatest {p : ℝ | 1 ≤ p ∧ BoxWins n p} (pStar n) := by
  have : NeZero n := ⟨by omega⟩
  exact pStar_greatest hn ⟨1, le_rfl, linear_wins⟩

theorem geometric_endpoint (hn : 3 ≤ n) : BoxWins n (pStar n) :=
  (geometric_greatest hn).1.2

theorem pStar_bounds (hn : 3 ≤ n) : 1 ≤ pStar n ∧ pStar n ≤ R n ∧ R n < 64 :=
  ⟨(geometric_greatest hn).1.1, boxWins_le_rectangle hn (geometric_endpoint hn), (rect_bounds hn).2⟩

theorem above_geometric (hn : 3 ≤ n) (hp : pStar n < p) : Defeat n p := by
  have : NeZero n := ⟨by omega⟩
  have hp1 := (pStar_bounds hn).1.trans hp.le
  exact (not_boxWins_iff_defeat hp1).mp fun h => hp.not_ge ((geometric_greatest hn).2 ⟨hp1, h⟩)

/-- Isolate the missing direction, without assuming downward closure. -/
theorem sharp_iff_lower (hn : 3 ≤ n) :
    SharpIn n ↔ ∀ p, RectTest n p → BoxWins n p := by
  constructor
  · intro sharp p h
    exact (sharp.2.2.2.1 p h.1).mpr ((rect_greatest hn).2 h)
  intro lower
  have hR := rect_greatest hn
  have hg : IsGreatest {p | 1 ≤ p ∧ BoxWins n p} (R n) :=
    ⟨⟨hR.1.1, lower _ hR.1⟩, fun _ h => boxWins_le_rectangle hn h.2⟩
  refine ⟨hR, hg, (geometric_greatest hn).unique hg, ?_, fun _ h => above_rectangle hn h⟩
  exact fun _ hp => ⟨boxWins_le_rectangle hn, fun h => lower _ ((rect_iff hn hp).mpr h)⟩

end Teichmuller
