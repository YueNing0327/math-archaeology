import JointEntropy.StableBalance
import JointEntropy.StableGains
import JointEntropy.MergeFinish

/-! An exponent interval for the actual all-table, all-competitor
problem. This part is independent of any dimensional lower certificate. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller
open Mix
variable {d n : ℕ} {p q : ℝ}

theorem defeat_raise (hp : 1 < p) (hpq : p < q) (h : Defeat (d+2) p) :
    Defeat (d+2) q := by
  obtain ⟨a,s,v,E,ha,hs,hE,hg⟩ := adjusted_defeat hp h
  refine defeat_rows (v := v) (hp.trans hpq) hs hE fun i => ?_
  have ht := (gain_average ha hp hpq hs v hE i).eventually
    (lt_mem_nhds (mul_pos (costFactor_pos hp hpq) (hg i)))
  obtain ⟨N,hN,hpos⟩ := ((eventually_gt_atTop (0:ℕ)).and ht).exists
  have : NeZero N := ⟨hN.ne'⟩
  by_contra! he
  exact (not_le.mpr hpos) (integral_nonpos (fun ω => he _ (draw_pos ha p q ω)))

theorem boxWins_down (hn : 3 ≤ n) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hw : BoxWins n q) : BoxWins n p := by
  have : NeZero n := ⟨by omega⟩
  rcases hp.eq_or_lt with rfl | hp'
  · exact linear_wins
  rcases hpq.eq_or_lt with rfl | hpq'
  · exact hw
  by_contra h
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  exact (defeat_raise hp' hpq' ((not_boxWins_iff_defeat hp).mp h)).not_boxWins hw

theorem boxWins_iff_le_pStar (hn : 3 ≤ n) (hp : 1 ≤ p) :
    BoxWins n p ↔ p ≤ pStar n :=
  ⟨fun h => (geometric_greatest hn).2 ⟨hp, h⟩,
   fun h => boxWins_down hn hp h (geometric_endpoint hn)⟩

theorem sharp_iff_endpoint (hn : 3 ≤ n) : SharpIn n ↔ BoxWins n (R n) := by
  rw [sharp_iff_lower hn]
  exact ⟨fun h => h _ (rect_greatest hn).1, fun h _ ht =>
    boxWins_down hn ht.1 ((rect_greatest hn).2 ht) h⟩

theorem sharp_iff_equal (hn : 3 ≤ n) : SharpIn n ↔ pStar n = R n :=
  ⟨fun h => h.2.2.1, fun he => (sharp_iff_endpoint hn).mpr (he ▸ geometric_endpoint hn)⟩

theorem sharp_of_first (hd : 9 ≤ d)
    (h₁ : ∀ m : ℕ, [NeZero m] → JointEntropy.Grid.FirstProjection d m d (R (d+2))) :
    SharpIn (d+2) :=
  (sharp_iff_equal (by omega)).mpr (JointEntropy.Grid.equality_of_first hd h₁)

end Teichmuller
