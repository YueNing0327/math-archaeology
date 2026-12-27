import JointEntropy.NarrowMerge
import JointEntropy.NineSheet
import JointEntropy.NineIrregular
import JointEntropy.NineTerminal

/-! The split at 2.3 is internal to the payment proof. No restriction on
the probe, the shape of the slices, or the positive input table remains. -/
open Set JointEntropy JointEntropy.Grid
namespace Teichmuller

theorem wins_at_nine {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 9) : BoxWins n (R 9) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq⟩ := Nine.at_endpoint
  have hp : 1 < R 9 := by linarith only [nine_range.1]
  apply boxWins_of_cuts (d := d+1) hp
  intro a ha hb
  have hs : PriceSafe a (R 9) 1.506 (Nine.B q) := fun k L hk hL =>
    Nine.balanced hq.1 k L hk hL (by rw [Fintype.card_fin]; exact hn') _
      (marginal_nonneg ha hp.le) hb
  exact Narrow.face_cuts_of_tests (P := Nine.tariff hq.1) (w := Nine.split) ha hp hs
    (Nine.reserve hq.1) (Nine.line_test hq hp) (Nine.can_pay nine_range)
    (Nine.sheet_test hq.1 nine_range)

theorem sharp_nine : SharpIn 9 :=
  (sharp_iff_endpoint (by decide)).mpr (wins_at_nine (by decide) le_rfl)

theorem sharp_from_nine {n : ℕ} (hn : 9 ≤ n) : SharpIn n := by
  rcases hn.eq_or_lt with he|hl
  · exact he ▸ sharp_nine
  · exact sharp_from_ten hl

theorem pStar_eq_R_from_nine {n : ℕ} (hn : 9 ≤ n) : pStar n = R n :=
  (sharp_from_nine hn).2.2.1

theorem bounds_to_nine {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 9) :
    R 9 ≤ pStar n ∧ pStar n ≤ R n :=
  ⟨(boxWins_iff_le_pStar hn (rect_greatest (by decide : 3 ≤ 9)).1.1).mp
    (wins_at_nine hn hn'), (pStar_bounds hn).2.1⟩

theorem wins_to_nine {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 9) {p : ℝ}
    (hp : p ∈ Icc 1 (R 9)) : BoxWins n p :=
  boxWins_down hn hp.1 hp.2 (wins_at_nine hn hn')

end Teichmuller


