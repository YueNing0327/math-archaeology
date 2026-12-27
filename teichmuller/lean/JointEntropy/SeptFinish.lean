import JointEntropy.OctFinish
import JointEntropy.AdaptiveMerge
import JointEntropy.SeptFund
import JointEntropy.SeptReserve
import JointEntropy.SeptSheet
import JointEntropy.SeptIrregular
import JointEntropy.SeptTerminal

/-! The split at 2.65 is internal to the payment proof. No restriction on
the probe, the shape of the slices, or the positive input table remains. -/
open Set JointEntropy JointEntropy.Grid
namespace Teichmuller

theorem wins_at_seven {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) : BoxWins n (R 7) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq⟩ := Sept.at_endpoint
  have hp : 1 < R 7 := by linarith only [sept_range.1]
  apply boxWins_of_cuts (d := d+1) hp
  intro a ha hb
  have hs : PriceSafe a (R 7) 1.776 (Sept.B q) := fun k L hk hL =>
    seven_balanced_price hq.1 (t₀ := Sept.T q) le_rfl k L hk hL (by rw [Fintype.card_fin]; exact hn') _
      (marginal_nonneg ha hp.le) hb
  exact Adaptive.face_cuts_of_tests (P := Sept.tariff hq.1) (w := Sept.plan) ha hp hs
    (Sept.reserve hq.1) (Sept.line_test hq hp) (Sept.can_pay sept_range)
    (Sept.sheet_of_funding hq.1 sept_range (Sept.funded sept_range))

theorem sharp_seven : SharpIn 7 :=
  (sharp_iff_endpoint (by decide)).mpr (wins_at_seven (by decide) le_rfl)

theorem sharp_from_seven {n : ℕ} (hn : 7 ≤ n) : SharpIn n := by
  rcases hn.eq_or_lt with he|hl
  · exact he ▸ sharp_seven
  · exact sharp_from_eight hl

theorem pStar_eq_R_from_seven {n : ℕ} (hn : 7 ≤ n) : pStar n = R n :=
  (sharp_from_seven hn).2.2.1

theorem bounds_to_seven {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) :
    R 7 ≤ pStar n ∧ pStar n ≤ R n :=
  ⟨(boxWins_iff_le_pStar hn (rect_greatest (by decide : 3 ≤ 7)).1.1).mp
    (wins_at_seven hn hn'), (pStar_bounds hn).2.1⟩

theorem wins_to_seven {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) {p : ℝ}
    (hp : p ∈ Icc 1 (R 7)) : BoxWins n p :=
  boxWins_down hn hp.1 hp.2 (wins_at_seven hn hn')

end Teichmuller


