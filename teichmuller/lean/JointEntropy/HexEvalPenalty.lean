import JointEntropy.HexEvalDefs

/-! six-small.md §§4–5. Extract the logarithmic multiplier with a
tangent at max(d,R/N). The branch selecting the affine cap implies a
small width; the converse is neither required nor used. -/

namespace JointEntropy.Hex.Eval
open Real Set

variable {N R x d : ℝ}

private theorem tangent (hx : 0 < x) (hd : 0 < d) :
    d*(log x-log d) ≤ x-d := by
  have h := log_le_sub_one_of_pos (div_pos hx hd)
  rw [log_div hx.ne' hd.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq
    (by rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_one])

private theorem dual_bound (hN : 0 < N) (hR : 0 ≤ R) (hx : 0 < x) :
    R*log x-N*max 0 (x-0.157) ≤ dualFee N R := by
  unfold dualFee
  split
  next h =>
    rcases le_total x 0.157 with hl | hl
    · exact (sub_le_self _ (mul_nonneg hN.le (le_max_left _ _))).trans
        (mul_le_mul_of_nonneg_left (log_le_log hx hl) hR)
    rw [max_eq_right (sub_nonneg.mpr hl)]
    have hd : (0:ℝ) < 0.157 := by norm_num
    have hu := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (log_le_log hd hl))
    linarith only [hu, mul_le_mul_of_nonneg_left (tangent hx hd) hN.le]
  next h =>
    have hr := lt_trans (mul_pos (by norm_num : (0:ℝ) < 0.157) hN) (lt_of_not_ge h)
    have ht := mul_le_mul_of_nonneg_left (tangent hx (div_pos hr hN)) hN.le
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne', mul_sub N, mul_div_cancel₀ _ hN.ne'] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left (le_max_right 0 (x-0.157)) hN.le]

/-- At u = 0 the multiplier must vanish. In the other case the log
identity uses the true nonzero section length and bad-row width. -/
theorem penalty (s : Scene) (hN : 0 < N) (hR : 0 ≤ R) (hu : s.u = 0 → R = 0) :
    -N*s.Q ≤ R*(s.t+log (s.b*exp s.ξ)-log s.u-s.u) + dualFee N R := by
  rcases s.hu.1.eq_or_lt with h | h
  · rw [hu h.symm, dualFee, ite_eq_left (mul_nonneg (by norm_num) hN.le), zero_mul,
      zero_mul, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN.le) (le_max_left _ _)
  have ht := dual_bound hN hR (div_pos (mul_pos s.hℓ.1 h) s.hb.1)
  rw [log_div (mul_pos s.hℓ.1 h).ne' s.hb.1.ne', log_mul s.hℓ.1.ne' h.ne'] at ht
  rw [Scene.Q, Scene.t, log_mul s.hb.1.ne' (exp_pos _).ne', log_exp]
  linarith only [ht]

private theorem cap_at_cut :
    -2*log 0.015 ≤ 2*log 2/0.157*(1-0.015) := by
  rw [show (0.015:ℝ) = 3/(2^3*5^2) by norm_num,
    log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow]
  norm_num
  linarith only [log_two_gt_d9, log_five_lt_d9, log_three_gt_d9]

private theorem log_branch {b : ℝ} (hb : 0.015 ≤ b) (hb' : b ≤ 1) :
    Cb b = -2*log b := by
  have ha : 0 ≤ (1-b)/0.985 := div_nonneg (sub_nonneg.mpr hb') (by norm_num)
  have hc : 0 ≤ (b-0.015)/0.985 := div_nonneg (sub_nonneg.mpr hb) (by norm_num)
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (by norm_num : (0:ℝ) < 0.015)) (mem_Ioi.mpr zero_lt_one)
    ha hc (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one,
    show (1-b)/0.985*0.015+(b-0.015)/0.985 = b by ring] at hj
  unfold Cb
  apply min_eq_right
  calc
    _ ≤ (1-b)/0.985 * (-2 * log 0.015) := by linarith only [hj]
    _ ≤ _ := (mul_le_mul_of_nonneg_left cap_at_cut ha).trans_eq (by ring)

theorem low_size (s : Scene) (hl : s.low = true) : s.b < 0.015 := by
  have hn : Cb s.b ≠ -2*log s.b := of_decide_eq_true hl
  exact lt_of_not_ge fun h => hn (log_branch h s.hb.2)

theorem cap_low (s : Scene) (hl : s.low = true) : 8.69 ≤ Cb s.b := by
  have hn : Cb s.b ≠ -2*log s.b := of_decide_eq_true hl
  have hb := low_size s hl
  have hh : Cb s.b = 2*log 2/0.157*(1-s.b) :=
    min_eq_left (le_of_not_ge fun h => hn (min_eq_right h))
  rw [hh]
  have hpos : 0 ≤ 2*log 2/0.157 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hb.le 1) hpos)
  norm_num
  linarith only [log_two_gt_d9]

theorem cap_high (s : Scene) (hl : s.low = false) : Cb s.b = -2*log s.b := by
  simpa only [Scene.low, decide_eq_false_iff_not, not_not] using hl

end JointEntropy.Hex.Eval

