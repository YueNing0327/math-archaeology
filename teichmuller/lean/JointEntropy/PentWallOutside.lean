import JointEntropy.PentWallRates
noncomputable section
open Set Real
namespace JointEntropy.Grid.PentProjection
variable {L b s h p : ℝ}
open Cross
variable {t v e a c : ℝ}
def Qbase (L s : ℝ) := L-s+s*log (s/L)+s*lift 1 L
theorem lift_nn (L : ℝ) : 0 ≤ lift 1 L :=
  mul_nonneg (by norm_num) (ξ_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem Qbase_nn (hL : 0 < L) (hs : 0 < s) : 0 ≤ Qbase L s := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hL hs)) hs.le
  rw [log_div hL.ne' hs.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne'] at h
  rw [Qbase,log_div hs.ne' hL.ne']
  linarith only [h,mul_nonneg hs.le (lift_nn L)]
theorem good_raw (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h) :
    s*core false L s h = Qbase L s + h := by
  have hp := add_pos_of_pos_of_nonneg hL hh
  simp only [core,ξ,Qbase,Bool.false_eq_true,ite_false,log_div hp.ne' hs.ne',log_div hp.ne' hL.ne',
    log_div hs.ne' hL.ne']
  field_simp
  ring
theorem log16 : 0.4608 ≤ log 1.6 := by
  have h := log_nonneg (show (1:ℝ) ≤ 1.6^3/2^2 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  norm_num at h
  linarith only [h,log_two_gt_d9]
theorem spare (hL : 0 < L) (hs : 0 < s) : 0.4608*s - 0.6*L ≤ Qbase L s := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 1.6*L/s by positivity)) hs.le
  rw [log_div (by positivity) hs.ne',log_mul (by norm_num) hL.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne'] at h
  rw [Qbase,log_div hs.ne' hL.ne']
  linarith only [h,mul_le_mul_of_nonneg_right log16 hs.le,mul_nonneg hs.le (lift_nn L)]
theorem well_paid (opp : Bool) (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h) :
    outside opp false L s h ≤ s*core opp L s h := by
  cases opp
  · rw [good_raw hL hs hh]
    let Z := max L h
    have h1 : L ≤ Z := le_max_left _ _
    have h2 : h ≤ Z := le_max_right _ _
    have hz := hL.trans_le h1
    simp only [outside,Bool.false_eq_true,ite_false]
    split
    · linarith only [Qbase_nn hL hs,hh]
    change 0.36*h*(1+(1.33+1.28*(s/Z-1))) ≤ _
    by_cases hb : 0 ≤ 0.4608*(s/Z)-0.622
    · have he := mul_le_mul_of_nonneg_right h2 hb
      rw [mul_sub Z,mul_left_comm Z,mul_div_cancel₀ _ hz.ne'] at he
      linarith only [he,spare hL hs,h1,hz]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hh (le_of_not_ge hb),Qbase_nn hL hs]
  · simp only [outside,ite_true,core,add_zero]
    exact mul_nonneg hs.le (add_nonneg (ξ_nonneg (by positivity)) (lift_nn L))
theorem opposite_raw (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h) :
    base true L b s h = b+Qbase L s + 2*h-s*log ((L+h)/L) := by
  have hx := good_raw hL hs hh
  simp only [core,Bool.false_eq_true,ite_false] at hx
  simp only [base,outside,core,ite_true]
  linarith only [hx]
theorem base_short (opp : Bool) (hL : 0 < L) (hs : 0 < s) (hh : 0 ≤ h) (hst : s ≤ 2*L) :
    b+Qbase L s ≤ base opp L b s h := by
  cases opp
  · rw [base,good_raw hL hs hh]
    let Z := max L h
    have hz : 0 < Z := hL.trans_le (le_max_left _ _)
    have hst' : s/Z ≤ 2 := (div_le_iff₀ hz).mpr (by linarith only [hst,show L ≤ Z from le_max_left _ _])
    simp only [outside,Bool.false_eq_true,ite_false,ite_true]
    have he := mul_le_mul_of_nonneg_left ((min_le_right (1.33+1.28*(s/Z-0)) (4+0.07*(s/Z))).trans
      (show 4+0.07*(s/Z) ≤ 4.14 by linarith)) hh
    simp only [sub_zero] at he
    unfold Z at he; linarith only [he,hh]
  · rw [opposite_raw hL hs hh]
    have hl := log_le_sub_one_of_pos (show 0 < (L+h)/L by positivity)
    rw [add_div,div_self hL.ne',add_comm,add_sub_cancel_right] at hl
    rw [add_div, div_self hL.ne',add_comm (1:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hl hs.le
    have h2 := mul_le_mul_of_nonneg_right hst (div_nonneg hh hL.le)
    rw [mul_assoc,mul_div_cancel₀ _ hL.ne'] at h2
    linarith only [h1,h2]
end JointEntropy.Grid.PentProjection
