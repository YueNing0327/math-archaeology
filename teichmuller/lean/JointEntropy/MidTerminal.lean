import JointEntropy.MidGroups
import JointEntropy.MidChord

open Set Real Teichmuller
namespace JointEntropy

noncomputable def terminalTime (v : ℝ) : ℝ :=
  -log v + min (log 2) (0.173*(1-v)/v)

/-- Use actual R, not the rounded numerical caps, at the endpoint. -/
theorem mid_terminal {r : ℕ} {p v : ℝ} (hr : 9 ≤ r)
    (hp : p ∈ Ioc (1:ℝ) (R (r+2))) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ terminalTime v + midB r (terminalTime v) := by
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  rcases le_total (log 2) (0.173*(1-v)/v) with h | h
  · have hshort : v ≤ 0.2 := by
      linarith only [(le_div_iff₀ hv.1).mp h, mul_le_mul_of_nonneg_right log_two_gt_d9.le hv.1.le]
    have he : terminalTime v = log (2/v) := by
      rw [terminalTime, min_eq_left h, log_div (by norm_num) hv.1.ne']
      ring
    rw [he]
    exact mid_short_line hr hp ⟨hv.1, hshort⟩
  have he : terminalTime v = midTime v := by rw [terminalTime, min_eq_right h]; rfl
  rw [he]
  rcases le_total (1/2) v with hlong | hmid
  · exact mid_long_line hr' ⟨hp.1, hp.2.trans (mid_upper_9 (by omega)).le⟩ ⟨hlong,hv.2⟩
  have hlow : 0.19 ≤ v := by
    linarith only [(div_le_iff₀ hv.1).mp h, mul_le_mul_of_nonneg_right log_two_lt_d9.le hv.1.le]
  obtain ⟨P,k,hP,hP',hk,hD,hQ⟩ := mid_groups hr
  exact mid_chord_price hr' hk ⟨hp.1.le,hp.2.trans hP⟩ hP' hD hQ
    ⟨hlow, by linarith only [hmid]⟩

end JointEntropy
