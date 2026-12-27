import JointEntropy.PentZeroGroup0
import JointEntropy.PentZeroGroup1

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem fee0 : val 281602206268 ≤ 2.4*0.035*log (1/0.035) := by
  have hh := log_lb (i := 35000000000) (j := 3352407217491) (by norm_num [val]) (by decide +kernel)
  rw [show val 35000000000 = 0.035 by norm_num [val]] at hh
  unfold val at *;push_cast at *;linarith only [hh]

theorem fee1 : val 382855716373 ≤ 2.4*0.055*log (1/0.055) := by
  have hh := log_lb (i := 55000000000) (j := 2900422093748) (by norm_num [val]) (by decide +kernel)
  rw [show val 55000000000 = 0.055 by norm_num [val]] at hh
  unfold val at *;push_cast at *;linarith only [hh]

theorem early (hp : p ∈ Ioc (1:ℝ) 9.411) : ZeroEarly p := by
  intro L t v hL ht hv
  have hl := hL.1
  have hu := hL.2
  rcases le_total L 0.01 with hh|hh
  · exact (small hp ⟨hl,hh⟩ ht hv).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sqrt_nonneg _)))
  rcases le_or_gt L 0.2 with h|h
  · have ha := apply_cert band0 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [hh,h,hu,hv.1,hv.2,ht.2]) (by norm_num [val])
    change remainder p t v (2*√(1/L)) 0 ≤ L+(1-t)*√(val 281602206268*L) at ha
    have hf := fee_lower (by norm_num : (0:ℝ) < 0.035) hl (by unfold tau;split_ifs <;> linarith) fee0
    linarith only [ha,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht.2)]
  · have ha := apply_cert band1 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [hh,h,hu,hv.1,hv.2,ht.2]) (by norm_num [val])
    change remainder p t v (2*√(1/L)) 0 ≤ L+(1-t)*√(val 382855716373*L) at ha
    have hf := fee_lower (by norm_num : (0:ℝ) < 0.055) hl (by unfold tau;split_ifs <;> linarith) fee1
    linarith only [ha,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht.2)]

end JointEntropy.Grid.PentProjection.Zero
