import JointEntropy.RefinedMerge
import JointEntropy.HexFirst
import JointEntropy.HexShare
import JointEntropy.Remaining

/-! The return charge, line test, first projection and endpoint
distribution are discharged. This is a reduction, not SharpIn 6:
the independent estimate on normalized sheets still has to be supplied. -/
open JointEntropy JointEntropy.Grid Set
namespace Teichmuller

theorem wins_of_six_sheets {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6)
    (ht : Refined.SheetTest Refined.plan (R 6)) : BoxWins n (R 6) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  have hp : 1 < R 6 := by linarith only [six_range.1]
  apply boxWins_of_cuts (d := d+1) hp
  intro a ha hb
  have hs : PriceSafe a (R 6) 2.0472 sixNegative := fun k L hk hL =>
    six_concrete_balanced k L hk hL (by rw [Fintype.card_fin]; exact hn') _
      (marginal_nonneg ha hp.le) hb
  exact Refined.cuts_of_sheets (w := Refined.plan) ha ⟨hp,le_rfl⟩ hs Hex.reserve
    (Hex.can_pay six_range) ht

theorem sharp_six_of_sheets (ht : Refined.SheetTest Refined.plan (R 6)) :
    SharpIn 6 :=
  (sharp_iff_endpoint (by decide)).mpr (wins_of_six_sheets (by decide) le_rfl ht)

end Teichmuller
