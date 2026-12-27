import JointEntropy.NineFinish
import JointEntropy.NarrowMerge
import JointEntropy.OctSheet
import JointEntropy.OctIrregular
import JointEntropy.OctTerminal

/-! The split at 2.5 is internal to the payment proof. No restriction on
the probe, the shape of the slices, or the positive input table remains. -/
open Set JointEntropy JointEntropy.Grid
namespace Teichmuller

theorem wins_at_eight {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 8) : BoxWins n (R 8) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq⟩ := Oct.at_endpoint
  have hp : 1 < R 8 := by linarith only [oct_range.1]
  apply boxWins_of_cuts (d := d+1) hp
  intro a ha hb
  have hs : PriceSafe a (R 8) 1.613 (Oct.B q) := fun k L hk hL =>
    Oct.balanced hq.1 k L hk hL (by rw [Fintype.card_fin]; exact hn') _
      (marginal_nonneg ha hp.le) hb
  exact Narrow.face_cuts_of_tests (P := Oct.tariff hq.1) (w := Oct.split) ha hp hs
    (Oct.reserve hq.1) (Oct.line_test hq hp) (Oct.can_pay oct_range)
    (Oct.sheet_test hq.1 oct_range)

theorem sharp_eight : SharpIn 8 :=
  (sharp_iff_endpoint (by decide)).mpr (wins_at_eight (by decide) le_rfl)

theorem sharp_from_eight {n : ℕ} (hn : 8 ≤ n) : SharpIn n := by
  rcases hn.eq_or_lt with he|hl
  · exact he ▸ sharp_eight
  · exact sharp_from_nine hl

theorem pStar_eq_R_from_eight {n : ℕ} (hn : 8 ≤ n) : pStar n = R n :=
  (sharp_from_eight hn).2.2.1

theorem bounds_to_eight {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 8) :
    R 8 ≤ pStar n ∧ pStar n ≤ R n :=
  ⟨(boxWins_iff_le_pStar hn (rect_greatest (by decide : 3 ≤ 8)).1.1).mp
    (wins_at_eight hn hn'), (pStar_bounds hn).2.1⟩

theorem wins_to_eight {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 8) {p : ℝ}
    (hp : p ∈ Icc 1 (R 8)) : BoxWins n p :=
  boxWins_down hn hp.1 hp.2 (wins_at_eight hn hn')

end Teichmuller


