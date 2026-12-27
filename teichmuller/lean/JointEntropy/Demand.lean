import JointEntropy.BudgetDefs
import Mathlib.Tactic.FieldSimp

/-! Monotonicities for the interval reductions in seven-next.md §3.1. -/

namespace JointEntropy

variable {F a a' e q q' x : ℝ}

theorem refund_nonneg (hF : 1 ≤ F) (ha : 0 < a) (he : 0 ≤ e) (he' : e ≤ F*a) :
    0 ≤ refund F a e := by
  have h : 0 < F := zero_lt_one.trans_le hF
  refine mul_nonneg (div_nonneg he h.le) (sub_nonneg.mpr ?_)
  rw [div_le_iff₀ (by positivity : 0 < 2*F*a)]
  linarith only [he', he]

theorem refund_mono (hF : 1 ≤ F) (ha : 0 < a) (hab : a ≤ a') (he : 0 ≤ e) :
    refund F a e ≤ refund F a' e := by
  have h : 0 < F := zero_lt_one.trans_le hF
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_left he
    (by positivity : 0 < 2*F*a) (mul_le_mul_of_nonneg_left hab (by positivity))) _)
    (div_nonneg he h.le)

/-- Concavity at y/x and 1 gives both logarithmic comparisons, without
having to distinguish y/x above or below one. -/
private theorem log_mix {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d) :
    x * Real.log (y/x) ≤ (x+d) * Real.log ((y+d)/(x+d)) := by
  have hp : 0 < x+d := by positivity
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (div_pos hy hx)) (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
    (div_nonneg hx.le hp.le) (div_nonneg hd hp.le)
    (by rw [← add_div, div_self hp.ne'])
  simp only [smul_eq_mul, Real.log_one, mul_zero, mul_one, add_zero] at h
  rw [show x/(x+d) * (y/x) + d/(x+d) = (y+d)/(x+d) by field_simp] at h
  calc
    _ = (x+d) * (x/(x+d) * Real.log (y/x)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

theorem demand_mono_a (hF : 1 ≤ F) (ha : 0 < a) (hab : a ≤ a') (hq : 0 ≤ q) :
    demand F a' q ≤ demand F a q := by
  have hm := log_mix (by positivity : 0 < 1+a) (by positivity : 0 < a+q) (sub_nonneg.mpr hab)
  rw [show 1+a+(a'-a) = 1+a' by ring, show a+q+(a'-a) = a'+q by ring,
    ← inv_div (1+a) (a+q), ← inv_div (1+a') (a'+q), Real.log_inv, Real.log_inv] at hm
  unfold demand
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (zero_le_one.trans hF)

theorem demand_mono_q (hF : 1 ≤ F) (ha : 0 < a) (hq : 0 ≤ q) (hqq' : q ≤ q') :
    demand F a q' ≤ demand F a q := by
  have h : 0 < F := zero_lt_one.trans_le hF
  have hq' := hq.trans hqq'
  unfold demand
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right hqq' _)))
    (by positivity)

theorem reserve_mono (ha : 0 < a) (hab : a ≤ a') (hx : 0 ≤ x) :
    a * Real.log (1+x/a) ≤ a' * Real.log (1+x/a') := by
  have hm := log_mix ha (by positivity : 0 < a+x) (sub_nonneg.mpr hab)
  have ha' := ha.trans_le hab
  rw [show a+(a'-a) = a' by ring, show a+x+(a'-a) = a'+x by ring,
      add_div, div_self ha.ne', add_div, div_self ha'.ne'] at hm
  exact hm

end JointEntropy
