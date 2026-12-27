import JointEntropy.HexLong
import JointEntropy.HexSupport
import JointEntropy.HexDual
import JointEntropy.HexWitness

/-! Two supports against a single tangent. The slope on the right
is evaluated at 0.111257, not at a rounded numerical contact. -/
open Set Teichmuller
namespace JointEntropy.Hex
variable {v p : ℝ}

private theorem compare_long (hp : p ∈ Icc (1:ℝ) 7.916331) (hv : v ∈ Ioc (0:ℝ) 1)
    (hc : 0.157*(1-v)/v ≤ Real.log 2) : heightFactor p v ≤ rectCap 6 v := by
  have ht : -Real.log v+0.157*(1-v)/v ≤ Real.log (2/v) := by
    rw [Real.log_div (by norm_num) hv.1.ne']
    linarith only [hc]
  exact (long_line hp hv hc).trans ((add_le_add ht
    ((sixNegative_mono ht).trans (sixNegative_le _))).trans (dual_le_rect hv))

theorem width_le (hv : v ∈ Ioc (0:ℝ) 1)
    (hc : Real.log 2 ≤ 0.157*(1-v)/v) : v ≤ 0.2 := by
  linarith only [(le_div_iff₀ hv.1).mp hc,
    mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hv.1.le]

private theorem compare_short (hv : v ∈ Ioc (0:ℝ) 1) (hv' : v ≤ 0.2) :
    heightFactor 7.91633 v ≤ rectCap 6 v := by
  have h := height_support (p := 7.91633) (x := 0.111255) (by norm_num)
    (by norm_num) ⟨hv.1,hv'⟩
  rcases le_total v 0.111255 with hl|hl
  · have hu := sub_nonneg.mpr (Real.log_le_log (by norm_num : (0:ℝ) < 2/0.111255)
      (div_le_div_of_nonneg_left (by norm_num) hv.1 hl))
    exact h.trans ((add_le_add left_value (mul_le_mul_of_nonneg_right left_slope hu)).trans
      (rect_tangent (x := 0.111255) (by norm_num) hv))
  · have hu := sub_nonpos.mpr (Real.log_le_log (div_pos (by norm_num : (0:ℝ)<2) hv.1)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ)<0.111255) hl))
    have ht : W 0.111257 + root 0.111257*(Real.log (2/v)-Real.log (2/0.111257)) ≤
        rectCap 6 v := rect_tangent (x := 0.111257) (by norm_num) hv
    have he : Real.log (0.111257/0.111255) =
        Real.log (2/0.111255)-Real.log (2/0.111257) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hy := right_value
    rw [he] at hy
    linarith only [ht,h,hy,mul_le_mul_of_nonpos_right right_slope hu]

theorem lower_test : RectTest 6 7.91633 := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  rcases le_total (0.157*(1-v)/v) (Real.log 2) with hc|hc
  · exact compare_long (by norm_num) hv hc
  · exact compare_short hv (width_le hv hc)

end JointEntropy.Hex

namespace Teichmuller

theorem six_range : R 6 ∈ Icc (7.91633:ℝ) 7.916331 :=
  ⟨(rect_greatest (by decide : 3 ≤ 6)).2 JointEntropy.Hex.lower_test, six_upper.le⟩

end Teichmuller
