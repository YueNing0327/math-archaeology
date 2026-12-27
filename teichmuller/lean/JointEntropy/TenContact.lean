import JointEntropy.TenTariff

/-! The stationary contact used in ten-normal.md. The signs below are
proved uniformly in the exponent. They locate a zero of grad - root;
no assertion about equality in the rectangular price test is used. -/

open Set
namespace JointEntropy.Ten

variable {p P v : ℝ}

/-- The logarithm of the factor subtracted from one decreases with p:
the increase of log(1+pv) is at most (P-p)v. -/
private theorem contact_factor (hp : 0 ≤ p) (hP : p ≤ P) (hv : v ∈ Ioo (0:ℝ) 1) :
    (1+P*v)*(1-v)^P ≤ (1+p*v)*(1-v)^p := by
  have hP0 := hp.trans hP
  have hv0 := hv.1
  have hx := sub_pos.mpr hv.2
  have ha : 0 < 1+p*v := by positivity
  have hb : 0 < 1+P*v := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', le_sub_iff_add_le, le_div_iff₀ ha] at h
  have hlog : 0 ≤ Real.log (1+P*v) - Real.log (1+p*v) :=
    sub_nonneg.mpr (Real.log_le_log ha (add_le_add_right (mul_le_mul_of_nonneg_right hP hv0.le) _))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hb.ne' (by positivity), Real.log_mul ha.ne' (by positivity),
    Real.log_rpow hx, Real.log_rpow hx]
  linarith only [h, mul_nonneg hlog (mul_nonneg hp hv0.le),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (sub_nonneg.mpr hP)]

theorem grad_mono_p (hp : 1 ≤ p) (hP : p ≤ P) (hv : v ∈ Ioo (0:ℝ) 1) :
    grad p v ≤ grad P v := by
  have hp0 := zero_lt_one.trans_le hp
  have hP0 := hp0.trans_le hP
  have hbase := contact_factor (le_refl 0) hp0.le hv
  simp only [zero_mul, add_zero, Real.rpow_zero, mul_one] at hbase
  have hfac := contact_factor hp0.le hP hv
  refine div_le_div_of_nonneg_right (mul_le_mul ?_ (sub_le_sub_left hfac 1)
    (sub_nonneg.mpr hbase) ?_) hv.1.le
  · exact sub_le_sub_left (one_div_le_one_div_of_le hp0 hP) _
  · exact sub_nonneg.mpr ((div_le_one hP0).mpr (hp.trans hP))

/-- The slope cap is admissible on the entire bracket, even before
imposing the stationary equation. -/
theorem root_range (hv : v ∈ Icc (0.1138:ℝ) 0.1142) :
    root v ∈ Ioo (1.430:ℝ) 1.431 := by
  have hv0 : 0 < v := by linarith only [hv.1]
  have h8 : (root v)^8 = 2/v := by
    rw [root, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (8:ℝ) ≠ 0), Real.rpow_one]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 8 (by unfold root; positivity)
    rw [h8, lt_div_iff₀ hv0]
    linarith only [hv.2]
  · apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [h8, div_lt_iff₀ hv0]
    linarith only [hv.1]

theorem contact_admissible (hv : Contact p v) : admissible (root v-1) := by
  obtain ⟨hl, hr⟩ := root_range hv.1
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem contact_left_power : (0.47224:ℝ) < (0.8862:ℝ)^(6.21:ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 100 (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
    show (6.21:ℝ)*100 = ((621:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem contact_right_power : (0.8858:ℝ)^(6.208:ℝ) < 0.4711 := by
  apply lt_of_pow_lt_pow_left₀ 125 (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
    show (6.208:ℝ)*125 = ((776:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem contact_left (hp : p ∈ Icc (6.208:ℝ) 6.21) :
    grad p 0.1138 < root 0.1138 := by
  have hg : grad 6.21 0.1138 < 1.4305 := by
    unfold grad
    rw [show (1:ℝ)-0.1138 = 0.8862 by norm_num]
    norm_num
    linarith only [contact_left_power]
  have hr : 1.4305 < root 0.1138 := by
    unfold root
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (8:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  exact lt_of_le_of_lt (grad_mono_p (by linarith only [hp.1]) hp.2 (by norm_num)) (hg.trans hr)

theorem contact_right (hp : p ∈ Icc (6.208:ℝ) 6.21) :
    root 0.1142 < grad p 0.1142 := by
  have hg : 1.431 < grad 6.208 0.1142 := by
    unfold grad
    rw [show (1:ℝ)-0.1142 = 0.8858 by norm_num]
    norm_num
    linarith only [contact_right_power]
  exact ((root_range (v := 0.1142) (by norm_num)).2.trans hg).trans_le
    (grad_mono_p (by norm_num) hp.1 (by norm_num))

theorem contact_exists (hp : p ∈ Icc (6.208:ℝ) 6.21) : ∃ v, Contact p v := by
  have hc : ContinuousOn (fun x => grad p x - root x) (Icc (0.1138:ℝ) 0.1142) := by
    intro x hx
    have hx0 : 0 < x := by linarith only [hx.1]
    have hx1 : 0 < 1-x := by linarith only [hx.2]
    have hx2 : 0 < 2/x := by positivity
    apply ContinuousAt.continuousWithinAt
    unfold grad root
    fun_prop (disch := positivity)
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc (by norm_num) hc
    (show (0:ℝ) ∈ Icc (grad p 0.1138 - root 0.1138) (grad p 0.1142 - root 0.1142)
      from ⟨sub_nonpos.mpr (contact_left hp).le, sub_nonneg.mpr (contact_right hp).le⟩)
  exact ⟨v, hv, sub_eq_zero.mp heq⟩

end JointEntropy.Ten
