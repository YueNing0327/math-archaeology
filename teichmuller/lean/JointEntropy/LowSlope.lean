import JointEntropy.LowDefs
import JointEntropy.LowPrice

/-! The rebate of seven-rebate.md §1 is retained in the entering-cell
estimate and spent only on the differential cost of the old cells.
No equality of old and new heights is required. -/
open Set
namespace JointEntropy.Low

variable {V t a δ ξ : ℝ}

/-- The second-order exponential remainder is monotone on the whole
line: it is nonnegative for positive arguments and nonpositive for
negative arguments. -/
private theorem exp_remainder_mono :
    Monotone (fun x : ℝ => Real.exp x - 1 - x - x^2/2) := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.exp y - 1 - y - y^2/2)
      (Real.exp x - 1 - x) x := by
    have hi := hasDerivAt_id' x
    convert (((Real.hasDerivAt_exp x).sub_const 1).fun_sub hi).fun_sub
      ((hi.pow 2).div_const 2) using 1
    ring
  refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) ?_
  intro x
  rw [(hd x).deriv]
  linarith only [Real.add_one_le_exp x]

private theorem B_le_positive_exp (P : Tariff) {T : ℝ} (hT : 0 ≤ T) :
    P.B T ≤ Real.exp T - 1 - T := by
  have h : 0 ≤ T-1+Real.exp (-T) := by linarith only [Real.add_one_le_exp (-T)]
  have hle := mul_le_of_le_one_left h (by linarith only [P.upper] : P.F-1 ≤ 1)
  refine (P.exp T).trans (hle.trans ?_)
  linarith only [exp_remainder_mono (neg_le_self hT)]

/-- seven-rebate.md §1 (1), with the positive part retained. -/
theorem rebate_gap (P : Tariff) {u T : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) :
    rebate P T ≤ Real.exp u - 1 - u - positivePrice P.F (u-T) + P.B (T-u) := by
  have hB := B_nonneg P (T-u)
  rw [rebate]
  rcases le_total u T with h | h
  · have hq : u^2/2 ≤ Real.exp u - 1 - u := by
      have h₀ := exp_remainder_mono hu
      simp only [Real.exp_zero] at h₀
      linarith only [h₀]
    rw [positivePrice, ite_eq_left (sub_nonpos.mpr h)]
    exact max_le (by linarith only [hq, hB, sq_nonneg u])
      (by linarith only [hq, B_support P T (T-u), sq_nonneg (u-P.slope T)])
  · have hmul := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hT))
      (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr h)))
    rw [sub_mul, mul_sub, ← Real.exp_add, add_sub_cancel] at hmul
    refine le_trans (b := P.B T) (max_le (B_nonneg P T)
      (sub_le_self _ (by positivity))) ?_
    linarith only [hmul, B_le_positive_exp P hT, positivePrice_le_exp P.lower (u-T), hB]

/-- The arriving cell leaves a rebate independent of its own height. -/
theorem new_price (P : Tariff) (hV : V ∈ Ioc (0:ℝ) t) (hδ : 0 ≤ δ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    price P (Real.log V - δ/V - Real.log a) ≤
      t/a + Real.log (V/t) - δ/V - rebate P (-Real.log (V/t)+δ/V) := by
  have ht := hV.1.trans_le hV.2
  have hu := sub_nonneg.mpr (Real.log_le_log ha.1 ha.2)
  have hT := add_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (div_pos hV.1 ht).le ((div_le_one ht).mpr hV.2))) (div_nonneg hδ hV.1.le)
  have h := rebate_gap P hu hT
  have he : Real.log t - Real.log a - (-Real.log (V/t)+δ/V) =
      Real.log V - δ/V - Real.log a := by
    rw [Real.log_div hV.1.ne' ht.ne']
    ring
  rw [Real.exp_sub, Real.exp_log ht, Real.exp_log ha.1,
    ← neg_sub (Real.log t - Real.log a) (-Real.log (V/t)+δ/V), he] at h
  unfold price
  linarith only [h, Real.log_div hV.1.ne' ht.ne']

variable {P : Tariff}

/-- The expansion of the positive premium costs at most the difference
of reciprocal heights. The factor exp(-ξ) absorbs the extra 1+ξ. -/
private theorem positive_charge (P : Tariff) (hV : V ∈ Ioc (0:ℝ) t) (hξ : 0 ≤ ξ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    positiveSlope P.F (Real.log V - ξ - Real.log a) * ((1+ξ)/V) ≤ 1/a - 1/t := by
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
  refine (mul_le_mul_of_nonneg_right (min_le_right (P.F-1)
    (max (Real.exp u - 1) 0)) hq).trans ?_
  rw [max_mul_of_nonneg _ _ hq, zero_mul, sub_mul, one_mul]
  exact max_le (sub_le_sub he hz) (sub_nonneg.mpr (one_div_le_one_div_of_le ha.1 ha.2))

/-- The rate is evaluated at a smaller argument than -log(V/t)+ξ.
The reserve at this larger argument pays for the full negative premium. -/
private theorem negative_charge (hr : Reserve P) (hV : V ∈ Ioc (0:ℝ) t)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    P.slope (-(Real.log V - ξ - Real.log a)) * ((1+ξ)/V) ≤ (V/t - 1 - Real.log (V/t) +
        rebate P (-Real.log (V/t)+ξ))/V := by
  have ht := hV.1.trans_le hV.2
  have hβ : V/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hV.1 ht, (div_le_one ht).mpr hV.2⟩
  have harg : -(Real.log V - ξ - Real.log a) ≤ -Real.log (V/t) + ξ := by
    rw [Real.log_div hV.1.ne' ht.ne']
    linarith only [Real.log_le_log ha.1 ha.2]
  have hm := mul_le_mul_of_nonneg_left (P.mono harg) (add_nonneg zero_le_one hξ.1)
  rw [← mul_div_assoc, mul_comm _ (1+ξ)]
  exact div_le_div_of_nonneg_right (hm.trans (hr _ _ hβ hξ)) hV.1.le

private theorem arg_deriv (hV : 0 < V) (δ a : ℝ) :
    HasDerivAt (fun s => Real.log s - δ/s - Real.log a) ((1+δ/V)/V) V := by
  have hdiv := (hasDerivAt_const V δ).div (hasDerivAt_id' V) hV.ne'
  convert ((Real.hasDerivAt_log hV.ne').fun_sub hdiv).sub_const (Real.log a) using 1
  field_simp
  ring

/-- Right upper tangent for an occupied cell at fixed height penalty. -/
theorem slope_price (hr : Reserve P) (hV : V ∈ Ioc (0:ℝ) t)
    (hδ : δ/V ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) :
    Grid.Ramp.Jet (fun s => price P (Real.log s - δ/s - Real.log a)) V
      ((1 + δ/V + (V/t-1-Real.log (V/t)) + rebate P (-Real.log (V/t)+δ/V))/V + (1/a - 1/t)) := by
  let u := fun s : ℝ => Real.log s - δ/s - Real.log a
  let q := (1+δ/V)/V
  have hd := (price_deriv P (u V)).comp V (arg_deriv hV.1 δ a)
  refine ⟨_, _, hd.hasDerivWithinAt, ?_, rfl, .of_forall (fun _ => le_rfl)⟩
  calc
    _ = q + P.slope (-u V)*q + positiveSlope P.F (u V)*q := by unfold q offset; ring
    _ ≤ q + (V/t-1-Real.log (V/t) + rebate P (-Real.log (V/t)+δ/V))/V + (1/a - 1/t) :=
      add_le_add (add_le_add le_rfl (negative_charge hr hV hδ ha)) (positive_charge P hV hδ.1 ha)
    _ = _ := by unfold q; ring

end JointEntropy.Low
