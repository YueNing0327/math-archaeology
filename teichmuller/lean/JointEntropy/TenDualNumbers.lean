import JointEntropy.TenTariff

/-! Endpoint certificates for the ten-dimensional dual price (ten-normal §2).
Five odd logarithm terms suffice after scaling the smaller arguments by 4. -/
namespace JointEntropy.Ten

private theorem log_step {u : ℝ} (hu : 1 ≤ u) :
    let x := (u-1)/(u+1)
    |1/2 * Real.log u - ∑ i ∈ Finset.range 5, x^(2*i+1)/(2*i+1)| ≤
      x^11 / (1-x^2) := by
  intro x
  have hpos : 0 < u+1 := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hu) hpos.le
  have hx' : x < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have heq : (1+x)/(1-x) = u := by
    rw [div_eq_iff (sub_pos.mpr hx').ne']
    unfold x
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le (x := x) (by rwa [abs_of_nonneg hx]) 5
  rw [heq, abs_of_nonneg hx] at h
  exact h

private theorem log_plus_left : (0.3576744:ℝ) < Real.log (1+0.430) := by
  have h := (abs_le.mp (log_step (u := 1+0.430) (by norm_num))).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_plus_right : Real.log (1+0.431) < 0.3583736 := by
  have h := (abs_le.mp (log_step (u := 1+0.431) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_minus_left : Real.log (1-1.58*0.430) < -1.137561 := by
  have h := (abs_le.mp (log_step (u := 4*(1-1.58*0.430)) (by norm_num))).2
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h, Real.log_two_gt_d9]

private theorem log_minus_right : (-1.142502:ℝ) < Real.log (1-1.58*0.431) := by
  have h := (abs_le.mp (log_step (u := 4*(1-1.58*0.431)) (by norm_num))).1
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h, Real.log_two_lt_d9]

theorem T_left : (0.599:ℝ) < T 0.430 := by
  unfold T C E
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.430)]
  linarith only [log_plus_left, log_minus_left]

theorem T_right : T 0.431 < 0.600 := by
  unfold T C E
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.431)]
  linarith only [log_plus_right, log_minus_right]

theorem T_slope_right : (0.017:ℝ)*0.431^2 <
    8*(0.431-Real.log (1+0.431)) +
      3.125/1.58^2*(Real.log (1-1.58*0.431)+1.58*0.431) := by
  linarith only [log_plus_right, log_minus_right]

end JointEntropy.Ten
