import JointEntropy.PentNormalLowerContact
import JointEntropy.PentNormalLowerCheck

open Set JointEntropy JointEntropy.PentLower
namespace Teichmuller
private theorem lower_five_test : RectTest 5 9.410 := by
  refine ⟨by norm_num,fun v hv => ?_⟩
  have hv0 := hv.1
  have he : rectCap 5 v = if v ≤ 1/4 then 4*((4/v)^(1/(4:ℝ))-1)-1 else
      3*((2/v)^(1/(3:ℝ))-1) := by norm_num [rectCap]
  rw [he]
  rcases le_total v 0.16 with h|h
  · rw [ite_eq_left (by linarith only [h]),show (9.410:ℝ) = 9.41 by norm_num]
    exact short_bound ⟨hv0,h⟩
  obtain ⟨h4,h3⟩ := long_bound (x := v) ⟨h,hv.2⟩
  refine (heightFactor_mono (by norm_num) (show (9.410:ℝ) ≤ 10 by norm_num) hv).trans ?_
  split
  · have ht : heightFactor 10 v+5 ≤ 4*(4/v)^(1/(4:ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
        one_div_mul_cancel (by norm_num : (4:ℝ) ≠ 0),Real.rpow_one,← mul_div_assoc,le_div_iff₀ hv0]
      linarith only [h4]
    linarith only [ht]
  · have ht : heightFactor 10 v+3 ≤ 3*(2/v)^(1/(3:ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
        one_div_mul_cancel (by norm_num : (3:ℝ) ≠ 0),Real.rpow_one,← mul_div_assoc,le_div_iff₀ hv0]
      linarith only [h3]
    linarith only [ht]

theorem five_lower : 9.410 ≤ R 5 :=
  (rect_greatest (by decide : 3 ≤ 5)).2 lower_five_test

end Teichmuller
