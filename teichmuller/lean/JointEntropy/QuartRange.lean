import JointEntropy.RectThreshold

/-! A single true rectangular witness in dimension 4. The width lies on
the narrow branch. All comparisons of real powers are reduced to
comparisons of integer powers at positive rational arguments. -/
namespace Teichmuller
open JointEntropy

private theorem four_witness : rectCap 4 0.082 < 6.9616 := by
  have hcut : (2:ℝ)^(2-((4:ℝ)-1)) = 1/2 := by
    rw [show (2:ℝ)-(4-1) = -((1:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hroot : (4/(0.082:ℝ))^(1/(3:ℝ)) < 1 + (1+6.9616)/3 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (3:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  unfold rectCap
  dsimp only
  rw [Nat.cast_ofNat, hcut, ite_eq_left (by norm_num : (0.082:ℝ) ≤ 1/2),
    show (4:ℝ)-1 = 3 by norm_num]
  linarith only [hroot]

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
theorem four_upper : R 4 < 13.1 := by
  refine lt_trans (b := (170/13:ℝ)) ?_ (by norm_num)
  have hbase : (0.918:ℝ)^((170/13):ℝ) <
      1 - 6.9616/((1-1/(170/13))*0.918/0.082) := by
    apply lt_of_pow_lt_pow_left₀ 13 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show ((170/13):ℝ)*13 = ((170:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcost : 6.9616 < heightFactor (170/13) 0.082 := by
    unfold heightFactor
    rw [show (1:ℝ)-0.082 = 0.918 by norm_num, mul_comm,
      ← div_lt_iff₀ (by norm_num : (0:ℝ) < (1-1/(170/13))*0.918/0.082)]
    linarith only [hbase]
  by_contra! h
  have ht := ((rect_iff (by norm_num : 3 ≤ 4) (by norm_num : (1:ℝ) ≤ 170/13)).mpr h).2
    0.082 (by norm_num)
  exact hcost.not_ge (ht.trans four_witness.le)

end Teichmuller

