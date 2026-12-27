import JointEntropy.NineControlledBase
import JointEntropy.NineDrop
import JointEntropy.NineRateGrowth
import JointEntropy.NineDual

/-! The nine-dimensional price, with a single loss of 0.16 per
moved unit. Only the cap estimate and the dual rate depend on this tier. -/

noncomputable section
namespace JointEntropy.Nine

def plan : Pairing.Plan := ⟨1/6, 0.506, 0.16, by norm_num, by norm_num, by norm_num⟩

def extra (q t : ℝ) := positiveSlope 1.506 t + rate q (-t)

theorem controlled {q : ℝ} (hq : admissible q) :
    Pairing.Controlled plan (price q) (extra q) := by
  have hz (t : ℝ) (ht : t ≤ 0) : rate q t = 0 := by
    have he : t ≤ T q := ht.trans (le_trans (by norm_num) (T_bounds hq).1)
    rw [rate, max_eq_right (sub_nonpos.mpr he), mul_zero, Real.exp_zero,
      sub_self, zero_div, min_eq_right (le_trans (by norm_num) hq.1)]
  exact Pairing.controlled_of_dual (P := plan) (F := 1.506) (B := B q) (R := rate q)
    (κ := 0.25) (α := 0.25/4.8) (by norm_num) (by norm_num [plan]) (by norm_num)
    (by norm_num) (by norm_num [plan]) (by norm_num [Pairing.L,plan])
    (rate_continuous q) (B_deriv hq)
    (fun t => ⟨(rate_mem hq t).1, (rate_mem hq t).2.trans hq.2⟩) hz
    (fun _ _ h => rate_model hq h) (fun _ h => drop_bound h)

end JointEntropy.Nine
