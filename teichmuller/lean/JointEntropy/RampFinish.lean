import JointEntropy.RampClaim
import JointEntropy.StableFinish

/-! Sharpness at every integer dimension at least eleven.
No residual grid, numerical, monotonicity, or geometric premise. -/
open Set

namespace JointEntropy.Grid

/-- paths.md §1 (5), on the actual step graphs used in the proof.
The price parameter r is fixed throughout the induction on d. -/
theorem first_projection {r : ℕ} {p : ℝ} (hr : 9 ≤ r)
    (hp : p ∈ Ioc 1 (Teichmuller.R (r+2))) (d m : ℕ) [NeZero m] :
    FirstProjection d m r p :=
  Ramp.first_of_claim (Ramp.clipped_claim (by exact_mod_cast hr) hp.1
    (fun _ hc => mid_normal hr hp hc))

end JointEntropy.Grid

namespace Teichmuller

/-- A strict competitor above R, a winning box for every positive table
at and below R, and attainment on both sides of the comparison. -/
theorem sharp_from_eleven {n : ℕ} (hn : 11 ≤ n) : SharpIn n := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  have hd : 9 ≤ d := by omega
  have hp : 1 < R (d+2) := by linarith only [(mid_range hn).1]
  exact sharp_of_first hd (fun m _ =>
    JointEntropy.Grid.first_projection hd ⟨hp,le_rfl⟩ d m)

theorem pStar_eq_R_from_eleven {n : ℕ} (hn : 11 ≤ n) : pStar n = R n :=
  (sharp_from_eleven hn).2.2.1

theorem boxWins_from_eleven {n : ℕ} (hn : 11 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    BoxWins n p ↔ p ≤ R n := (sharp_from_eleven hn).2.2.2.1 p hp

end Teichmuller
