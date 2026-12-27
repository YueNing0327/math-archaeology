import JointEntropy.ThreeFinish

/-! The price parameter counts the maximum number of ordinary steps.
Fewer vertices do not invalidate a single inequality. This gives a
common geometric lower bound in the remaining dimensions without
asserting the missing sharp endpoints. -/
open Set JointEntropy JointEntropy.Grid
namespace Teichmuller

theorem lower_from_larger {n N : ℕ} (hn : 3 ≤ n) (hle : n ≤ N) (hN : 11 ≤ N) :
    BoxWins n (R N) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  obtain ⟨r,rfl⟩ : ∃ r, N = r+2 := ⟨N-2,by omega⟩
  have : NeZero d := ⟨by omega⟩
  have hr : 9 ≤ r := by omega
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  have hp := mid_range hN
  have hp' : R (r+2) ∈ Ioc 1 (R (r+2)) := ⟨by linarith only [hp.1],le_rfl⟩
  apply boxWins_of_cuts (d := d+1) hp'.1
  intro a ha hb
  have hsafe : PriceSafe a (R (r+2)) 1.377 (midB r) := by
    intro k L hk hL
    apply mid_balanced_price hr' k L hk hL _ _ (marginal_nonneg ha hp'.1.le) hb
    rw [Fintype.card_fin]
    exact_mod_cast hle
  exact faceCuts_of_rows ha hp'.1 hsafe (fun k _ _ A =>
    normal_row hr hp' ha k (region_measurable A) (region_sub A))
    (tangential_of_first hr' (Ico_subset_Icc_self hp)
      (fun m _ => first_projection hr hp' d m) ha)

theorem common_lower {n : ℕ} (hn : 3 ≤ n) :
    R (max n 11) ≤ pStar n :=
  (geometric_greatest hn).2 ⟨(rect_greatest (hn.trans (le_max_left _ _))).1.1,
    lower_from_larger hn (le_max_left _ _) (le_max_right _ _)⟩

theorem small_bounds {n : ℕ} (hn : 3 ≤ n) (hN : n ≤ 11) :
    R 11 ≤ pStar n ∧ pStar n ≤ R n := by
  exact ⟨by simpa only [max_eq_right hN] using common_lower hn, (pStar_bounds hn).2.1⟩

end Teichmuller
