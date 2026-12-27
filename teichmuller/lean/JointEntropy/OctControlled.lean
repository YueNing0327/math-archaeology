import JointEntropy.NineControlledBase
import JointEntropy.OctDrop
import JointEntropy.OctRateGrowth
import JointEntropy.OctDual

/-! The eight-dimensional price, with a single loss of 0.27 per
moved unit. The negative-side rate is capped by q ≤ 0.612, whereas
the common budget also covers the positive-side slope 0.613. -/

noncomputable section
namespace JointEntropy.Oct

def plan : Pairing.Plan := ⟨1/6, 0.613, 0.27, by norm_num, by norm_num, by norm_num⟩

def extra (q t : ℝ) := positiveSlope 1.613 t + rate q (-t)

theorem controlled {q : ℝ} (hq : admissible q) :
    Pairing.Controlled plan (price q) (extra q) := by
  have hz (t : ℝ) (ht : t ≤ 0) : rate q t = 0 := by
    have he : t ≤ T q := ht.trans (le_trans (by norm_num) (T_bounds hq).1)
    rw [rate, max_eq_right (sub_nonpos.mpr he), mul_zero, Real.exp_zero,
      sub_self, zero_div, min_eq_right (le_trans (by norm_num) hq.1)]
  exact Pairing.controlled_of_dual (P := plan) (F := 1.613) (B := B q) (R := rate q)
    (κ := 0.10) (α := 0.10/4.12) (by norm_num) (by norm_num [plan]) (by norm_num)
    (by norm_num) (by norm_num [plan]) (by norm_num [Pairing.L,plan])
    (rate_continuous q) (B_deriv hq)
    (fun t => ⟨(rate_mem hq t).1, (rate_mem hq t).2.trans (hq.2.trans (by norm_num [plan]))⟩) hz
    (fun _ _ h => rate_model hq h) (fun _ h => drop_bound h)

end JointEntropy.Oct
