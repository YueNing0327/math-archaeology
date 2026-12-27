import JointEntropy.OctDualCycle
import JointEntropy.OctRateBudget
import JointEntropy.OctControlled
import JointEntropy.OctReserve
import JointEntropy.LowDefs
import JointEntropy.OctBudgetDefs

noncomputable section
open Set
namespace JointEntropy.Oct
variable {q : ℝ}

def tariff (hq : admissible q) : Low.Tariff where
  F := 1.613
  B := B q
  slope := rate q
  lower := by norm_num
  upper := by norm_num
  cont := rate_continuous q
  diff := B_deriv hq
  zero := B_of_nonpos hq
  flat := by
    intro t ht
    rw [rate, max_eq_right (by linarith only [ht,(T_bounds hq).1]), mul_zero, Real.exp_zero,
      sub_self, zero_div, min_eq_right (by linarith only [hq.1])]
  mono := rate_mono q
  bound := fun t => ⟨(rate_mem hq t).1, (rate_mem hq t).2.trans
    (hq.2.trans (by norm_num))⟩
  exp := by rw [show (1.613:ℝ)-1 = 0.613 by norm_num]; exact B_exp hq

theorem reserve (hq : admissible q) : Low.Reserve (tariff hq) := by
  intro β ξ hβ hξ
  exact (rate_reserve hq (by linarith only [(T_bounds hq).1]) hβ hξ).trans
    (le_add_of_nonneg_right (le_max_left _ _))

theorem paired (hq : admissible q) :
    Pairing.Controlled plan (Low.price (tariff hq)) (Low.offset (tariff hq)) :=
  controlled hq

end JointEntropy.Oct


