import JointEntropy.TenPrice
import JointEntropy.TenReserve
import JointEntropy.TenDual
import JointEntropy.RampDefs

/-! The two tangential estimates of ten-normal.md §6. Unlike the middle
tariff, this dual has a derivative everywhere, even at either clip. -/
open Set
namespace JointEntropy.Ten.Ramp

variable {r V t a δ ξ : ℝ}

/-- Freeze an entering cell's positive premium at the full width t. -/
theorem new_price (hr : admissible r) (hV : V ∈ Ioc (0:ℝ) t) (hδ : 0 ≤ δ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    price r (Real.log V - δ/V - Real.log a) ≤ t/a + Real.log (V/t) - δ/V := by
  have ht := hV.1.trans_le hV.2
  have h : Real.log V - δ/V - Real.log a ≤ Real.log t - Real.log a :=
    sub_le_sub ((sub_le_self _ (div_nonneg hδ hV.1.le)).trans
      (Real.log_le_log hV.1 hV.2)) le_rfl
  have hp := (positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.431) h).trans
    (positivePrice_le_exp (by norm_num) _)
  rw [Real.exp_sub, Real.exp_log ht, Real.exp_log ha.1] at hp
  rw [price, Real.log_div hV.1.ne' ht.ne']
  linarith only [hp, B_nonneg hr (-(Real.log V - δ/V - Real.log a))]

/-- The expansion of the positive premium costs at most the difference
of reciprocal heights. The factor exp(-ξ) absorbs the extra 1+ξ. -/
private theorem positive_charge (hV : V ∈ Ioc (0:ℝ) t) (hξ : 0 ≤ ξ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    positiveSlope 1.431 (Real.log V - ξ - Real.log a) * ((1+ξ)/V) ≤ 1/a - 1/t := by
  let u := Real.log V - ξ - Real.log a
  have hq : 0 ≤ (1+ξ)/V := div_nonneg (add_nonneg zero_le_one hξ) hV.1.le
  have hz : 1/t ≤ (1+ξ)/V :=
    (one_div_le_one_div_of_le hV.1 hV.2).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hξ) hV.1.le)
  have he : Real.exp u * ((1+ξ)/V) ≤ 1/a := by
    have hexp := Real.exp_pos ξ
    calc
      _ = ((1+ξ)/Real.exp ξ)/a := by
        rw [show u = Real.log V - ξ - Real.log a by rfl, Real.exp_sub, Real.exp_sub,
          Real.exp_log hV.1, Real.exp_log ha.1]
        have hv := hV.1
        have ha' := ha.1
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_one hexp).mpr (by simpa [add_comm] using Real.add_one_le_exp ξ)) ha.1.le
  refine (mul_le_mul_of_nonneg_right (min_le_right (1.431-1)
    (max (Real.exp u - 1) 0)) hq).trans ?_
  rw [max_mul_of_nonneg _ _ hq, zero_mul, sub_mul, one_mul]
  exact max_le (sub_le_sub he hz) (sub_nonneg.mpr (one_div_le_one_div_of_le ha.1 ha.2))

/-- The rate is evaluated at a smaller argument than -log(V/t)+ξ.
The reserve at this larger argument pays for the full negative premium. -/
private theorem negative_charge (hr : admissible r) (hV : V ∈ Ioc (0:ℝ) t)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    rate r (-(Real.log V - ξ - Real.log a)) * ((1+ξ)/V) ≤ (V/t - 1 - Real.log (V/t))/V := by
  have ht := hV.1.trans_le hV.2
  have hβ : V/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hV.1 ht, (div_le_one ht).mpr hV.2⟩
  have harg : -(Real.log V - ξ - Real.log a) ≤ -Real.log (V/t) + ξ := by
    rw [Real.log_div hV.1.ne' ht.ne']
    linarith only [Real.log_le_log ha.1 ha.2]
  have hT : 0.58 ≤ T r := by linarith only [(T_bounds hr).1]
  have hm := mul_le_mul_of_nonneg_left (rate_mono r harg) (add_nonneg zero_le_one hξ.1)
  rw [← mul_div_assoc, mul_comm _ (1+ξ)]
  exact div_le_div_of_nonneg_right (hm.trans (rate_reserve hr hT hβ hξ)) hV.1.le

private theorem arg_deriv (hV : 0 < V) (δ a : ℝ) :
    HasDerivAt (fun s => Real.log s - δ/s - Real.log a) ((1+δ/V)/V) V := by
  have hdiv := (hasDerivAt_const V δ).div (hasDerivAt_id' V) hV.ne'
  convert ((Real.hasDerivAt_log hV.ne').fun_sub hdiv).sub_const (Real.log a) using 1
  field_simp
  ring

/-- Right upper tangent for an occupied cell at fixed height penalty. -/
theorem slope_price (hr : admissible r) (hV : V ∈ Ioc (0:ℝ) t)
    (hδ : δ/V ∈ Icc 0 (min (Real.log 2) (0.173*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    Grid.Ramp.Jet (fun s => price r (Real.log s - δ/s - Real.log a)) V
      ((1 + δ/V + (V/t-1-Real.log (V/t)))/V + (1/a - 1/t)) := by
  let u := fun s : ℝ => Real.log s - δ/s - Real.log a
  let q := (1+δ/V)/V
  have hd := (price_deriv hr (u V)).comp V (arg_deriv hV.1 δ a)
  refine ⟨_, _, hd.hasDerivWithinAt, ?_, rfl, .of_forall (fun _ => le_rfl)⟩
  calc
    _ = q + rate r (-u V)*q + positiveSlope 1.431 (u V)*q := by unfold q; ring
    _ ≤ q + (V/t-1-Real.log (V/t))/V + (1/a - 1/t) :=
      add_le_add (add_le_add le_rfl (negative_charge hr hV hδ ha)) (positive_charge hV hδ.1 ha)
    _ = _ := by rw [add_div]

end JointEntropy.Ten.Ramp
