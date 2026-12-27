import JointEntropy.OctTariff

/-! Endpoint certificates for the eight-dimensional dual price (eight-normal §2).
Five odd logarithm terms suffice after inverting the smaller arguments. -/
namespace JointEntropy.Oct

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

private theorem log_plus_left : (0.4768548:ℝ) < Real.log (1+0.611) := by
  have h := (abs_le.mp (log_step (u := 1+0.611) (by norm_num))).1
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_plus_right : Real.log (1+0.613) < 0.4780961 := by
  have h := (abs_le.mp (log_step (u := 1+0.613) (by norm_num))).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_minus_left : Real.log (1-0.10*0.611) < -0.06304630 := by
  have h := (abs_le.mp (log_step (u := (1-0.10*0.611)⁻¹) (by norm_num))).1
  rw [Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_minus_right : (-0.06325934:ℝ) < Real.log (1-0.10*0.613) := by
  have h := (abs_le.mp (log_step (u := (1-0.10*0.613)⁻¹) (by norm_num))).2
  rw [Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem T_left : (0.258:ℝ) < T 0.611 := by
  unfold T C E
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.611)]
  linarith only [log_plus_left, log_minus_left]

theorem T_right : T 0.613 < 0.259 := by
  unfold T C E
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.613)]
  linarith only [log_plus_right, log_minus_right]

theorem T_slope_right : (0.005:ℝ)*0.613^2 <
    6*(0.613-Real.log (1+0.613)) +
      4.12/0.10^2*(Real.log (1-0.10*0.613)+0.10*0.613) := by
  linarith only [log_plus_right, log_minus_right]

/-- The contact bracket ends one thousandth before the price cap. -/
theorem T_slope_contact : (0.006:ℝ)*0.612^2 <
    6*(0.612-Real.log (1+0.612)) +
      4.12/0.10^2*(Real.log (1-0.10*0.612)+0.10*0.612) := by
  have hp : Real.log (1+0.612) < 0.477476 := by
    have h := (abs_le.mp (log_step (u := 1+0.612) (by norm_num))).2
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith only [h]
  have hm : (-0.06315282:ℝ) < Real.log (1-0.10*0.612) := by
    have h := (abs_le.mp (log_step (u := (1-0.10*0.612)⁻¹) (by norm_num))).2
    rw [Real.log_inv] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith only [h]
  linarith only [hp, hm]

end JointEntropy.Oct
