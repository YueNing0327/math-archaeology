import JointEntropy.DecRampClaim
import JointEntropy.DecPhysical
import JointEntropy.DecMerge
import JointEntropy.TenTerminal
import JointEntropy.TenDualCycle

/-! Ten dimensions and the common lower range in smaller dimensions.
The selected dual slope is produced by the stationary-width proof,
not supplied as an input. -/
open Set JointEntropy JointEntropy.Grid
namespace Teichmuller

theorem wins_at_ten {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) : BoxWins n (R 10) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨q,hq⟩ := Ten.at_endpoint
  have hp : 1 < R 10 := by linarith only [ten_range.1]
  apply boxWins_of_cuts (d := d+1) hp
  intro a ha hb
  have hs : PriceSafe a (R 10) 1.431 (Ten.B q) := fun k L hk hL =>
    Ten.balanced hq.1 k L hk hL (by rw [Fintype.card_fin]; exact hn') _
      (marginal_nonneg ha hp.le) hb
  exact faceCuts_of_rows ha hp hs (Dec.normal_cuts ha hq hp)
    (Dec.tangential_of_first hq.1 ten_range (fun m _ =>
      Dec.Ramp.first_projection hq hp d m) ha)

theorem sharp_ten : SharpIn 10 :=
  (sharp_iff_endpoint (by decide)).mpr (wins_at_ten (by decide) le_rfl)

theorem sharp_from_ten {n : ℕ} (hn : 10 ≤ n) : SharpIn n := by
  rcases hn.eq_or_lt with he|hl
  · exact he ▸ sharp_ten
  · exact sharp_from_eleven hl

theorem pStar_eq_R_from_ten {n : ℕ} (hn : 10 ≤ n) : pStar n = R n :=
  (sharp_from_ten hn).2.2.1

theorem bounds_to_ten {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) :
    R 10 ≤ pStar n ∧ pStar n ≤ R n :=
  ⟨(boxWins_iff_le_pStar hn (rect_greatest (by decide : 3 ≤ 10)).1.1).mp
    (wins_at_ten hn hn'), (pStar_bounds hn).2.1⟩

theorem wins_to_ten {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 10) {p : ℝ}
    (hp : p ∈ Icc 1 (R 10)) : BoxWins n p :=
  boxWins_down hn hp.1 hp.2 (wins_at_ten hn hn')

end Teichmuller
