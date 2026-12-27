import JointEntropy.SeptDefs
import JointEntropy.PositivePrice

namespace JointEntropy.Sept

/-- At the knee the exponential price already pays the entire refund. -/
private theorem price_at_knee :
    0.20 ≤ positivePrice 1.776 (Real.log 1.776) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1.776)
    (by norm_num : (1.776:ℝ) ≤ 2 * 0.9804^6)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.9804)
  unfold positivePrice
  rw [ite_eq_right (Real.log_pos (by norm_num : (1:ℝ) < 1.776)).not_ge,
    ite_eq_left le_rfl, Real.exp_log (by norm_num)]
  linarith only [h, ht, Real.log_two_lt_d9]

/-- A shift by log 2 either clips to zero or removes at least the
superadditive contribution of log 2. Both cover the knee price. -/
theorem shift_refund {t : ℝ} (ht : 0 < t) (hsmall : t ≤ 1/1.776) :
    0.20 ≤ positivePrice 1.776 (-Real.log t) -
      positivePrice 1.776 (-Real.log t - Real.log 2) := by
  have hmono := positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.776)
  rcases le_total (-Real.log t - Real.log 2) 0 with h | h
  · have hlog := Real.log_le_log ht hsmall
    rw [one_div, Real.log_inv] at hlog
    have hzero := hmono h
    rw [positivePrice_zero] at hzero
    exact (price_at_knee.trans (hmono (show Real.log 1.776 ≤ -Real.log t by linarith only [hlog]))).trans
      (by linarith only [hzero])
  · have htwo := price_at_knee.trans (hmono
      (Real.log_le_log (by norm_num : (0:ℝ) < 1.776) (by norm_num : (1.776:ℝ) ≤ 2)))
    have hadd := positivePrice_superadd (by norm_num : (1:ℝ) ≤ 1.776)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) h
    rw [show Real.log 2 + (-Real.log t - Real.log 2) = -Real.log t by ring] at hadd
    linarith only [htwo, hadd]

end JointEntropy.Sept
