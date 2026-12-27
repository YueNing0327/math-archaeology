import JointEntropy.PentNormalRateCheck
import JointEntropy.PentProjectionRates
import JointEntropy.PentNormalAngle
open Set Real
namespace JointEntropy.Grid.PentProjection
open JointEntropy.Cross
variable {p L t r b : ℝ}
noncomputable def unitFee (p t : ℝ) := 0.36*((1-t)/t)*ω p t
noncomputable def cash (p t : ℝ) := -log t - unitFee p t

theorem basic_rate (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 1) :
    0.36*ω p t ≤ 0.3222 ∧ 0.36*ω p t ≤ 3.06*t := by
  have hp0 := zero_lt_one.trans hp.1
  have ht0 := ht.1
  have hk : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.1.le)
  have hu : 1-1/p ≤ 0.895 := by
    linarith only [one_div_le_one_div_of_le hp0 hp.2]
  have hb := one_add_mul_self_le_rpow_one_add (neg_le_neg ht.2) hp.1.le
  rw [← sub_eq_add_neg] at hb
  rw [ω]
  constructor
  · linarith only [hu,mul_nonneg hk (rpow_nonneg (sub_nonneg.mpr ht.2) p)]
  · have h := mul_le_mul_of_nonneg_left (show 1-(1-t)^p ≤ p*t by linarith only [hb]) hk
    rw [← mul_assoc,sub_mul _ _ p,one_mul,one_div_mul_cancel hp0.ne'] at h
    linarith only [h,mul_le_mul_of_nonneg_right hp.2 ht0.le,ht0]

theorem tangents (ht : 0 < t) (n : ℕ) : 1+0.693*n-2^n*t ≤ -log t := by
  have h := log_le_sub_one_of_pos (show 0 < 2^n*t by positivity)
  rw [log_mul (by positivity) ht.ne',log_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) n]

theorem bar_log (ht : 0 < t) : barrier t ≤ -log t := by
  unfold barrier
  simp only [max_le_iff]
  exact ⟨⟨⟨⟨by linarith only [tangents ht 1],by linarith only [tangents ht 2]⟩,
    by linarith only [tangents ht 3]⟩,by linarith only [tangents ht 4]⟩,by linarith only [tangents ht 5]⟩

theorem half_rate (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 0.5) :
    0.36*ω p t ≤ halfRate t ∧ halfRate t ≤ 0.3222 := by
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,by linarith only [ht.2]⟩
  have hh := Pent.kover hp.1 (show p ≤ 9.5 by linarith only [hp.2]) hi
  rw [show kernel p t = ω p t*(1-t) by unfold kernel ω;ring] at hh
  have he := le_of_mul_le_mul_right hh (show 0 < 1-t by linarith only [ht.2])
  have hz : 0 ≤ ω p t := by
    have hp0 := zero_lt_one.trans hp.1
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.1.le))
      (sub_nonneg.mpr (rpow_le_one (sub_nonneg.mpr hi.2) (sub_le_self _ hi.1) hp0.le))
  have hu : 0 ≤ 2*(1-t)^10/(2-t) := div_nonneg (by positivity) (by linarith only [ht.2])
  unfold Pent.over at he;unfold halfRate
  constructor <;> linarith only [he,hz,hu]

theorem low_cash (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 0.5) :
    0.31 ≤ cash p t := by
  have ht0 := ht.1
  have hi : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,by linarith only [ht.2]⟩
  have hx := sub_nonneg.mpr hi.2
  have he : unitFee p t*t = (1-t)*(0.36*ω p t) := by unfold unitFee;field_simp
  unfold cash
  rcases le_total t 0.02 with h|h
  · have hfee : unitFee p t ≤ 3.06 := by
      apply le_of_mul_le_mul_right _ ht0
      linarith only [he,mul_le_mul_of_nonneg_left (basic_rate hp hi).2 hx,sq_nonneg t]
    linarith only [hfee,tangents ht0 5,h]
  have hm := rpow_le_rpow_of_exponent_ge' hx (sub_le_self _ ht0.le)
    (zero_lt_one.trans hp.1).le (show p ≤ 10 by linarith only [hp.2])
  norm_num at hm
  have hu : 1-1/p ≤ 0.895 := by
    linarith only [one_div_le_one_div_of_le (zero_lt_one.trans hp.1) hp.2]
  have hh : 0.36*ω p t ≤ tenthRate t := by
    unfold ω tenthRate
    have hv := sub_nonneg.mpr (rpow_le_one hx (sub_le_self _ ht0.le) (zero_lt_one.trans hp.1).le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu (sub_le_sub_left hm _) hv (by norm_num)) (by norm_num)
  apply le_of_mul_le_mul_right _ ht0
  linarith only [he,(rate_box t ⟨h,ht.2⟩).1,mul_le_mul_of_nonneg_right (bar_log ht0) ht0.le,
    mul_le_mul_of_nonneg_left hh hx]

end JointEntropy.Grid.PentProjection
