import JointEntropy.NineTariff

/-! Endpoint certificates for the nine-dimensional dual price (nine-normal §2).
Five odd logarithm terms suffice after inverting the smaller arguments. -/
namespace JointEntropy.Nine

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

private theorem log_plus_left : (0.4087928:ℝ) < Real.log (1+0.505) := by
  have h := (abs_le.mp (log_step (u := 1+0.505) (by norm_num))).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_plus_right : Real.log (1+0.506) < 0.4094572 := by
  have h := (abs_le.mp (log_step (u := 1+0.506) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_minus_left : Real.log (1-0.25*0.505) < -0.1349609 := by
  have h := (abs_le.mp (log_step (u := (1-0.25*0.505)⁻¹) (by norm_num))).1
  rw [Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_minus_right : (-0.1352472:ℝ) < Real.log (1-0.25*0.506) := by
  have h := (abs_le.mp (log_step (u := (1-0.25*0.506)⁻¹) (by norm_num))).2
  rw [Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem T_left : (0.261:ℝ) < T 0.505 := by
  unfold T C E
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.505)]
  linarith only [log_plus_left, log_minus_left]

theorem T_right : T 0.506 < 0.262 := by
  unfold T C E
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.506)]
  linarith only [log_plus_right, log_minus_right]

theorem T_slope_right : (0.015:ℝ)*0.506^2 <
    7*(0.506-Real.log (1+0.506)) +
      4.8/0.25^2*(Real.log (1-0.25*0.506)+0.25*0.506) := by
  linarith only [log_plus_right, log_minus_right]

end JointEntropy.Nine
