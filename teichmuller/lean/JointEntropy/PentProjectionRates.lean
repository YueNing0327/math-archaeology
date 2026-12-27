import JointEntropy.PentWallRates

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Real
variable {L b T r : ℝ}

private theorem tangent (hL : 0 < L) (hr : 0 < r) (hT : 0 < T) :
    T*log (L/T) ≤ r*log (L/r) + (T-r)*(log (L/r)-1) := by
  have h := log_le_sub_one_of_pos (div_pos hr hT)
  rw [log_div hr.ne' hT.ne'] at h
  rw [log_div hL.ne' hT.ne',log_div hL.ne' hr.ne']
  linarith only [(le_div_iff₀ hT).mp (show log r - log T + 1 ≤ r/T by linarith only [h])]

private theorem lower (hL : 0 < L) (hr : 0 < r) : r * (1-r/L) ≤ r*log (L/r) := by
  have h := one_sub_inv_le_log_of_pos (div_pos hL hr)
  rw [inv_div] at h
  exact mul_le_mul_of_nonneg_left h hr.le

theorem early_entropy (hL : 0 < L) (hb : b ∈ Icc (0:ℝ) L) (hT : 0 < T)
    (hr : r ∈ Ioc (0:ℝ) L) (htr : T ≤ r) :
    min b (L-r)*min (0.6*T*log (L/T)/b) (0.6*(1-b/L)) ≤ r*(0.6*log (L/r)) := by
  have ha := sub_nonneg.mpr ((div_le_one hL).mpr hb.2)
  have hu : 0 ≤ min b (L-r) := le_min hb.1 (sub_nonneg.mpr hr.2)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right (0.6*T*log (L/T)/b) (0.6*(1-b/L))) hu
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left (0.6*T*log (L/T)/b) (0.6*(1-b/L))) hu
  rcases le_total (L-b) r with he|he
  · refine h₁.trans ?_
    rw [min_eq_right (by linarith only [he] : L-r ≤ b)]
    have h : 1-b/L ≤ r/L := by rw [one_sub_div hL.ne']; exact div_le_div_of_nonneg_right he hL.le
    have hh : (L-r)*(r/L) = r*(1-r/L) := by field_simp
    linarith only [hh,lower hL hr.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr.2)]
  rw [min_eq_left (by linarith only [he] : b ≤ L-r)] at h₁ h₂ ⊢
  rcases le_total 1 (log (L/r)) with hh|hh
  · refine h₂.trans ?_
    have h : b*(0.6*T*log (L/T)/b) ≤ 0.6*T*log (L/T) := by
      by_cases hz : b = 0
      · rw [hz,zero_mul]
        exact mul_nonneg (by positivity) (log_nonneg ((one_le_div hT).mpr (htr.trans hr.2)))
      · rw [mul_div_cancel₀ _ hz]
    linarith only [h,tangent hL hr.1 hT,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (sub_nonneg.mpr hh)]
  · refine h₁.trans ?_
    have hpos := hr.1.trans_le he
    have h : (L-b)*(1-(L-b)/L) = b*(1-b/L) := by field_simp;ring
    linarith only [h,lower hL hpos,tangent hL hr.1 hpos,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr hh)]

end JointEntropy.Grid.PentProjection
