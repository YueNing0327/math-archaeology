import JointEntropy.MidRange
import JointEntropy.MidPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Short normal lines in unified_mid.md §1. Before the actual price
junction use the feasible rectangular last width b=1. Beyond it, compare
slopes in the width variable and anchor the bound at the exact junction.
-/
noncomputable section
namespace JointEntropy
open Set Teichmuller

variable {r : ℕ} {p v : ℝ}

/-- The factor subtracted from one in the derivative decreases in the
exponent. Compare the logarithms using the tangent at 1 + p v. -/
private theorem short_antitone {P : ℝ} (hp : 1 < p) (hpP : p ≤ P)
    (hv : 0 < v) (hv1 : v < 1) :
    (1 + P*v) * (1-v)^P ≤ (1 + p*v) * (1-v)^p := by
  have hp0 := zero_lt_one.trans hp
  have hP := hp0.trans_le hpP
  have hx := sub_pos.mpr hv1
  have ha : 0 < 1+p*v := by positivity
  have hb : 0 < 1+P*v := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', le_sub_iff_add_le, le_div_iff₀ ha] at h
  have hlog : 0 ≤ Real.log (1+P*v) - Real.log (1+p*v) :=
    sub_nonneg.mpr (Real.log_le_log ha (add_le_add_right (mul_le_mul_of_nonneg_right hpP hv.le) _))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hb.ne' (by positivity), Real.log_mul ha.ne' (by positivity),
    Real.log_rpow hx, Real.log_rpow hx]
  linarith only [h, mul_nonneg hlog (mul_nonneg hp0.le hv.le),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (sub_nonneg.mpr hpP)]

private theorem short_derivative (p : ℝ) (hv : v ∈ Ioc (0:ℝ) 0.1125) :
    HasDerivAt (fun w => heightFactor p w + 1.377 * Real.log w)
      ((1.377*v - (1-1/p)*(1-(1+p*v)*(1-v)^p)) / v^2) v := by
  have hv0 := hv.1
  have hx : 0 < 1-v := by linarith only [hv.2]
  have hid := hasDerivAt_id' v
  have hw := hid.const_sub 1
  have h1 := (hw.const_mul (1-1/p)).div hid hv0.ne'
  have h2 := (hw.rpow_const (p := p) (.inl hx.ne')).const_sub 1
  convert (h1.mul h2).add ((Real.hasDerivAt_log hv0.ne').const_mul 1.377) using 1
  · rfl
  dsimp only [Pi.div_apply]
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

/-- The test from the actual threshold, not from a rounded exponent. -/
private theorem short_cost (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (R (r+2))) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ (r:ℝ) * (Real.exp (Real.log (2/v)/r) - 1) := by
  have hn : 3 ≤ r+2 := by omega
  have h := ((rect_iff hn hp.1.le).mpr hp.2).2 v hv
  refine (h.trans (rectCap_le_cost hn hv (b := 1) (by norm_num))).trans_eq ?_
  have hv0 := hv.1
  simp only [rectCost, Nat.cast_add, Nat.cast_ofNat, mul_one, div_one,
    show (r:ℝ) + 2 - 1 - 1 = (r:ℝ) by ring]
  rw [Real.rpow_def_of_pos (by positivity), show Real.log (2/v) * (1/(r:ℝ)) =
    Real.log (2/v)/(r:ℝ) by ring]
  ring

private theorem short_junction (hr : 9 ≤ r) :
    let w := 2 / (1.377:ℝ)^r
    w ∈ Ioc (0:ℝ) 0.1125 ∧ Real.log (2/w) = (r:ℝ)*Real.log 1.377 := by
  have hpos : 0 < (1.377:ℝ)^r := by positivity
  have hpow : 2 ≤ (0.1125:ℝ) * 1.377^r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.377) hr) (by norm_num))
    norm_num
  refine ⟨⟨by positivity, (div_le_iff₀ hpos).mpr hpow⟩, ?_⟩
  rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0), Real.log_pow]

/-- Bernoulli with exponent 1.07 reduces the slope estimate at 6.07
to a polynomial certificate. The discarded terms are nonnegative on
the whole interval, not just at its rational endpoints. -/
private theorem cutoff_slope (hv : v ∈ Icc (0:ℝ) 0.1125) :
    1 - (1 + 6.07*v) * (1-v)^(6.07:ℝ) ≤ 1.645*v := by
  have hv0 := hv.1
  have hv1 : 0 ≤ 1-v := by linarith only [hv.2]
  have h := one_add_mul_self_le_rpow_one_add (s := -v) (p := 1.07)
    (by linarith only [hv.2]) (by norm_num)
  rw [← sub_eq_add_neg] at h
  have hpow : (1-v)^(6.07:ℝ) = (1-v)^5 * (1-v)^(1.07:ℝ) := by
    rw [show (6.07:ℝ) = (5:ℕ) + (1.07:ℝ) by norm_num,
      Real.rpow_add (show 0 < 1-v by linarith only [hv.2]), Real.rpow_natCast]
  rw [hpow]
  have hbound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (pow_nonneg hv1 5))
    (show 0 ≤ 1 + 6.07*v by positivity)
  have hpoly : 0 ≤ v * (0.1125-v) *
      (14.62 - 61.12*v + v^2 * (100.9 - 81*v) + 40*v^4) := by
    have h₁ : 0 ≤ 14.62 - 61.12*v := by linarith only [hv.2]
    have h₂ : 0 ≤ 100.9 - 81*v := by linarith only [hv.2]
    have h₃ := sub_nonneg.mpr hv.2
    positivity
  linarith only [hbound, hpoly, hv0, pow_nonneg hv0 2, pow_nonneg hv0 3,
    pow_nonneg hv0 4, pow_nonneg hv0 5, pow_nonneg hv0 6, pow_nonneg hv0 7]

private theorem short_mono (hp : p ∈ Ioc (1:ℝ) 6.07) :
    MonotoneOn (fun v => heightFactor p v + 1.377 * Real.log v) (Ioc (0:ℝ) 0.1125) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun v hv => (short_derivative p hv).continuousAt.continuousWithinAt)
    (fun v hv => (short_derivative p (interior_subset hv)).hasDerivWithinAt) ?_
  intro v hv'
  have hv : v ∈ Ioc (0:ℝ) 0.1125 := interior_subset hv'
  have hp0 := zero_lt_one.trans hp.1
  have hγ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.1.le)
  have hγ' := sub_le_sub_left (one_div_le_one_div_of_le hp0 hp.2) 1
  have hl := short_antitone hp.1 hp.2 hv.1 (by linarith only [hv.2])
  have hu := (sub_le_sub_left hl 1).trans (cutoff_slope (Ioc_subset_Icc_self hv))
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  refine (mul_le_mul_of_nonneg_left hu hγ).trans ?_
  have ha := mul_le_mul_of_nonneg_right hγ'
    (show 0 ≤ 1.645*v from mul_nonneg (by norm_num) hv.1.le)
  refine ha.trans ?_
  norm_num
  linarith only [hv.1]

/-- At the exact cutoff w = 2/(1.377)^r the rectangular test pays for
the tangent, and the slope estimate carries the payment to every v ≤ w. -/
private theorem short_after (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (R (r+2)))
    (hv : 0 < v) (ht : Real.log 1.377 < Real.log (2/v)/(r:ℝ)) :
    heightFactor p v ≤ Real.log (2/v) + (r:ℝ) * (1.377 - 1 - Real.log 1.377 +
      (1.377-1)*(Real.log (2/v)/(r:ℝ) - Real.log 1.377)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let w := 2 / (1.377:ℝ)^r
  obtain ⟨hw, hlog⟩ := short_junction hr
  have hw0 : 0 < w := hw.1
  have hvw : v < w := by
    have h := (lt_div_iff₀ hr0).mp ht
    rw [mul_comm, ← hlog] at h
    apply (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ) < 2) hw0 hv).mp
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
  have hP : p ∈ Ioc (1:ℝ) 6.07 :=
    ⟨hp.1, hp.2.trans (mid_upper_9 (by omega)).le⟩
  have h := short_mono hP ⟨hv, hvw.le.trans hw.2⟩ hw hvw.le
  have hc := short_cost hr hp ⟨hw0, hw.2.trans (by norm_num)⟩
  change heightFactor p w ≤ (r:ℝ) * (Real.exp (Real.log (2/w)/r) - 1) at hc
  change Real.log (2/w) = _ at hlog
  rw [hlog, mul_div_cancel_left₀ _ hr0.ne', Real.exp_log (by norm_num)] at hc
  rw [Real.log_div (by norm_num) hw0.ne'] at hlog
  have he : (r:ℝ)*(Real.log (2/v)/(r:ℝ)) = Real.log (2/v) := mul_div_cancel₀ _ hr0.ne'
  have hvlog := Real.log_div (by norm_num : (2:ℝ) ≠ 0) hv.ne'
  change heightFactor p v + 1.377*Real.log v ≤ heightFactor p w + 1.377*Real.log w at h
  linarith only [hc, h, hlog, he, hvlog]

theorem mid_short_line (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (R (r+2))) (hv : v ∈ Ioc (0:ℝ) 0.2) :
    heightFactor p v ≤ Real.log (2/v) + midB r (Real.log (2/v)) := by
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith only [hr']
  have ht : 2.3 ≤ Real.log (2/v) := by
    have h10 : (10:ℝ) ≤ 2/v := (le_div_iff₀ hv.1).mpr (by linarith only [hv.2])
    refine le_trans ?_ (Real.log_le_log (by norm_num) h10)
    rw [Real.log_ten_eq]
    linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have ht' : 0 < Real.log (2/v)/(r:ℝ) := div_pos (by linarith only [ht]) hr0
  rw [midB_tail hr' ht, positivePrice, ite_eq_right ht'.not_ge]
  split
  · have hc := short_cost hr hp ⟨hv.1, hv.2.trans (by norm_num)⟩
    linarith only [hc, mul_div_cancel₀ (Real.log (2/v)) hr0.ne']
  · rename_i hn
    exact short_after hr hp hv.1 (not_le.mp hn)

end JointEntropy
