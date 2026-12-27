import JointEntropy.PentNormalRateCore
open Set Real
namespace JointEntropy.Grid.PentProjection
open JointEntropy.Cross
variable {p L t r b : ℝ}
theorem quad_log (ht : t ∈ Ioc (0:ℝ) 1) : 1-t+(1-t)^2/2 ≤ -log t := by
  let F := fun x : ℝ => log x+(1-x)+(1-x)^2/2
  have hd (x : ℝ) (hx : x ∈ Icc t 1) : HasDerivAt F (x⁻¹-1-(1-x)) x := by
    have h0 := ht.1.trans_le hx.1
    have h := (hasDerivAt_id' x).const_sub 1
    convert ((Real.hasDerivAt_log h0.ne').add h).add ((h.pow 2).div_const 2) using 1
    norm_num;ring
  have hm : MonotoneOn F (Icc t 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x⁻¹-1-(1-x)) (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    intro x hx
    have h0 := ht.1.trans_le (interior_subset hx).1
    apply le_of_mul_le_mul_left _ h0
    rw [mul_zero,mul_sub,mul_sub,mul_inv_cancel₀ h0.ne']
    linarith only [sq_nonneg (1-x)]
  have h := hm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2
  unfold F at h;rw [log_one] at h;linarith only [h]

theorem mid_cash (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 0.85) :
    0.075 ≤ cash p t := by
  rcases le_total t 0.5 with h|h
  · linarith only [low_cash hp ⟨ht.1,h⟩]
  have hi : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,by linarith only [ht.2]⟩
  have ht0 := ht.1
  have he : unitFee p t*t = (1-t)*(0.36*ω p t) := by unfold unitFee;field_simp
  unfold cash;apply le_of_mul_le_mul_right _ ht0
  linarith only [he,mul_le_mul_of_nonneg_left (basic_rate hp hi).1 (sub_nonneg.mpr hi.2),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht0) ht0.le,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2),h,ht.2]

theorem high_cash (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0.85:ℝ) 1) :
    0.59*(1-t)/t ≤ cash p t := by
  have ht0 : 0 < t := by linarith only [ht.1]
  have hi : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,ht.2⟩
  have he : unitFee p t*t = (1-t)*(0.36*ω p t) := by unfold unitFee;field_simp
  have hu := sub_nonneg.mpr ht.2
  have hh : 0.9122 ≤ t*(1+(1-t)/2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) hu,ht.1]
  unfold cash;rw [div_le_iff₀ ht0]
  linarith only [he,mul_le_mul_of_nonneg_left (basic_rate hp hi).1 hu,
    mul_le_mul_of_nonneg_left (quad_log hi) ht0.le,mul_le_mul_of_nonneg_left hh hu]

theorem cash_nn (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ cash p t := by
  rcases le_total t 0.85 with h|h
  · linarith only [mid_cash hp ⟨ht.1,h⟩]
  exact (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) ht.1.le).trans
    (high_cash hp ⟨h,ht.2⟩)

theorem liquid_eq (hL : 0 < L) (hr : 0 < r) : liquid p false L r = cash p (r/L) := by
  simp only [liquid,inside,Bool.false_eq_true,ite_false,one_mul,cash,unitFee]
  rw [log_div hL.ne' hr.ne',log_div hr.ne' hL.ne',show (1-r/L)/(r/L) = (L-r)/r by field_simp]
  ring

theorem liquid_false (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : 0 < L) :
    ∀ r ∈ Ioc (0:ℝ) L, 0 ≤ liquid p false L r := by
  intro r hr;rw [liquid_eq hL hr.1]
  exact cash_nn hp ⟨div_pos hr.1 hL,(div_le_one hL).mpr hr.2⟩

end JointEntropy.Grid.PentProjection
