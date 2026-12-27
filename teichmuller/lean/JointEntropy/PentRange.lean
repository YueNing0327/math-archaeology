import JointEntropy.RectThreshold

/-! A single true rectangular witness in dimension 5. The width lies on
the narrow branch. All comparisons of real powers are reduced to
comparisons of integer powers at positive rational arguments. -/
namespace Teichmuller
open JointEntropy

private theorem five_witness : rectCap 5 0.101 < 5.03448 := by
  have hcut : (2:ℝ)^(2-((5:ℝ)-1)) = 1/4 := by
    rw [show (2:ℝ)-(5-1) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hroot : (4/(0.101:ℝ))^(1/(4:ℝ)) < 1 + (1+5.03448)/4 := by
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  unfold rectCap
  dsimp only
  rw [Nat.cast_ofNat, hcut, ite_eq_left (by norm_num : (0.101:ℝ) ≤ 1/4),
    show (5:ℝ)-1 = 4 by norm_num]
  linarith only [hroot]

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
theorem five_upper : R 5 < 9.411 := by
  refine lt_trans (b := (687/73:ℝ)) ?_ (by norm_num)
  have hbase : (0.899:ℝ)^((687/73):ℝ) <
      1 - 5.03448/((1-1/(687/73))*0.899/0.101) := by
    apply lt_of_pow_lt_pow_left₀ 73 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show ((687/73):ℝ)*73 = ((687:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcost : 5.03448 < heightFactor (687/73) 0.101 := by
    unfold heightFactor
    rw [show (1:ℝ)-0.101 = 0.899 by norm_num, mul_comm,
      ← div_lt_iff₀ (by norm_num : (0:ℝ) < (1-1/(687/73))*0.899/0.101)]
    linarith only [hbase]
  by_contra! h
  have ht := ((rect_iff (by norm_num : 3 ≤ 5) (by norm_num : (1:ℝ) ≤ 687/73)).mpr h).2
    0.101 (by norm_num)
  exact hcost.not_ge (ht.trans five_witness.le)

end Teichmuller

