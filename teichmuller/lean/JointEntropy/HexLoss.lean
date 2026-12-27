import JointEntropy.HexPrice

/-! Six-normal §5: the new label and the old labels use the same rebate.
At an old negative slope no positive charge has been spent. The reciprocal
of the smaller height pays the loss from the new label's logarithm. -/
open Set
namespace JointEntropy.Hex

variable {V t a r δ ξ : ℝ}

private theorem B_le_positive_exp (T : ℝ) : sixNegative T ≤ Real.exp T - 1 - T := by
  obtain ⟨m,hm,h⟩ := sixNegative_dual T
  have hm' : m ∈ Icc (0:ℝ) (2.0472-1) := ⟨hm.1, by linarith only [hm.2]⟩
  have hc := positivePrice_affine_le hm' 0
  simp only [positivePrice, le_refl, ite_true, mul_zero] at hc
  have he := (positivePrice_affine_le hm' T).trans (positivePrice_le_exp (by norm_num) T)
  linarith only [hc, he, h, returnDual_nonneg hm.1]

private theorem B_support {u : ℝ} (hu : 0 ≤ u) (T : ℝ) :
    sixNegative T - sixNegativeSlope T*u ≤ sixNegative (T-u) := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  have hc : Continuous sixNegative :=
    continuous_iff_continuousAt.mpr fun x => (sixNegative_deriv x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope sixNegative sixNegativeSlope
    (sub_lt_self T h) hc.continuousOn (fun y _ => sixNegative_deriv y)
  rw [sub_sub_cancel, eq_div_iff h.ne'] at he
  linarith only [he, mul_le_mul_of_nonneg_right (slope_mono hx.2.le) hu]

theorem rebate_gap {β u T : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (hT : 0 ≤ T) :
    rebate β T u ≤ Real.exp u - 1 - u - positivePrice 2.0472 (u-T) + sixNegative (T-u) := by
  have hB := sixNegative_nonneg (T-u)
  rw [rebate]
  rcases le_total u T with h | h
  · have hq := Real.quadratic_le_exp_of_nonneg hu
    rw [positivePrice, ite_eq_left (sub_nonpos.mpr h), saved]
    have hm := le_max_left (sixNegativeSlope T-β) 0
    exact max_le (by linarith only [hq, hB, sq_nonneg u])
      (by linarith only [hq, B_support hu T, mul_le_mul_of_nonneg_right hm hu,
        sq_nonneg (u-max (sixNegativeSlope T-β) 0)])
  · have hmul := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hT))
      (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr h)))
    rw [sub_mul, mul_sub, ← Real.exp_add, add_sub_cancel] at hmul
    refine le_trans (b := sixNegative T) (max_le (sixNegative_nonneg T)
      ((sub_le_self _ (mul_nonneg hβ hu)).trans (sub_le_self _ (by positivity)))) ?_
    linarith only [hmul, B_le_positive_exp T,
      positivePrice_le_exp (by norm_num : (1:ℝ) ≤ 2.0472) (u-T), hB]

/-- The arriving cell surrenders at most β times its own log height. -/
theorem new_price (hV : V ∈ Ioc (0:ℝ) t) (hδ : 0 ≤ δ)
    (hr : r ∈ Ioc (0:ℝ) t) :
    price (Real.log V - δ/V - Real.log r) ≤
      t/r + Real.log (V/t) - δ/V - rebate (V/t) (-Real.log (V/t)+δ/V) (Real.log t - Real.log r) := by
  have ht := hV.1.trans_le hV.2
  have hu := sub_nonneg.mpr (Real.log_le_log hr.1 hr.2)
  have hT := add_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (div_pos hV.1 ht).le ((div_le_one ht).mpr hV.2))) (div_nonneg hδ hV.1.le)
  have h := rebate_gap (div_pos hV.1 ht).le hu hT
  have he : Real.log t - Real.log r - (-Real.log (V/t)+δ/V) =
      Real.log V - δ/V - Real.log r := by
    rw [Real.log_div hV.1.ne' ht.ne']
    ring
  rw [Real.exp_sub, Real.exp_log ht, Real.exp_log hr.1,
    ← neg_sub (Real.log t - Real.log r) (-Real.log (V/t)+δ/V), he] at h
  unfold price
  linarith only [h, Real.log_div hV.1.ne' ht.ne']

/-- The expansion of the positive premium costs at most the difference
of reciprocal heights. The factor exp(-ξ) absorbs the extra 1+ξ. -/
private theorem positive_charge (hV : V ∈ Ioc (0:ℝ) t) (hξ : 0 ≤ ξ)
    (ha : a ∈ Ioc (0:ℝ) t) :
    positiveSlope 2.0472 (Real.log V - ξ - Real.log a) * ((1+ξ)/V) ≤ 1/a - 1/t := by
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
  refine (mul_le_mul_of_nonneg_right (min_le_right (2.0472-1)
    (max (Real.exp u - 1) 0)) hq).trans ?_
  rw [max_mul_of_nonneg _ _ hq, zero_mul, sub_mul, one_mul]
  exact max_le (sub_le_sub he hz) (sub_nonneg.mpr (one_div_le_one_div_of_le ha.1 ha.2))

private theorem arg_deriv (hV : 0 < V) (δ a : ℝ) :
    HasDerivAt (fun s => Real.log s - δ/s - Real.log a) ((1+δ/V)/V) V := by
  have hdiv := (hasDerivAt_const V δ).div (hasDerivAt_id' V) hV.ne'
  convert ((Real.hasDerivAt_log hV.ne').fun_sub hdiv).sub_const (Real.log a) using 1
  field_simp
  ring

private theorem charge_shift (hV : V ∈ Ioc (0:ℝ) t) (ha : a ∈ Ioc (0:ℝ) t)
    (hr : r ∈ Ioc (0:ℝ) t) :
    (V/t)*(Real.log t - Real.log r)/V ≤ 1/min a r - 1/t := by
  have ht := hV.1.trans_le hV.2
  have hV0 := hV.1
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hr.1)
  rw [Real.log_div ht.ne' hr.1.ne'] at hl
  calc
    _ = (Real.log t - Real.log r)/t := by field_simp
    _ ≤ (t/r-1)/t := div_le_div_of_nonneg_right hl ht.le
    _ = 1/r - 1/t := by field_simp
    _ ≤ _ := sub_le_sub (one_div_le_one_div_of_le (lt_min ha.1 hr.1) (min_le_right _ _)) le_rfl

private theorem old_charge (hr : Reserve) (hV : V ∈ Ioc (0:ℝ) t)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.157*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) (hr' : r ∈ Ioc (0:ℝ) t) :
    offset (Real.log V - ξ - Real.log a) * ((1+ξ)/V) ≤
      (V/t-1-Real.log (V/t) + rebate (V/t) (-Real.log (V/t)+ξ) (Real.log t-Real.log r))/V +
        (1/min a r - 1/t) := by
  have ht := hV.1.trans_le hV.2
  have hβ : V/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hV.1 ht, (div_le_one ht).mpr hV.2⟩
  let y := Real.log V - ξ - Real.log a
  let u := Real.log t - Real.log r
  let T := -Real.log (V/t) + ξ
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.log_le_log hr'.1 hr'.2)
  rw [offset]
  rcases le_total y 0 with hy | hy
  · rw [positive_flat hy, zero_add, ← mul_div_assoc, mul_comm _ (1+ξ)]
    have harg : -y ≤ T := by
      unfold y T
      rw [Real.log_div hV.1.ne' ht.ne']
      linarith only [Real.log_le_log ha.1 ha.2]
    have hm := mul_le_mul_of_nonneg_left (slope_mono harg) (add_nonneg zero_le_one hξ.1)
    have he : max 0 (saved (V/t) T) ≤ rebate (V/t) T u + V/t*u := by
      rw [rebate]
      exact max_le (add_nonneg (le_max_left _ _) (mul_nonneg hβ.1.le hu))
        (sub_le_iff_le_add.mp (le_max_right _ _))
    refine le_trans ?_ (add_le_add le_rfl (charge_shift hV ha hr'))
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hV.1.le
    exact (hm.trans (hr _ _ hβ hξ)).trans
      ((add_le_add le_rfl he).trans_eq (add_assoc _ _ _).symm)
  · rw [negative_flat (neg_nonpos.mpr hy), add_zero]
    have hb : 0 ≤ V/t - 1 - Real.log (V/t) :=
      sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1)
    refine le_trans (positive_charge hV hξ.1 ha) ?_
    refine le_add_of_nonneg_of_le (div_nonneg (add_nonneg hb (le_max_left _ _)) hV.1.le) ?_
    exact sub_le_sub (one_div_le_one_div_of_le (lt_min ha.1 hr'.1) (min_le_left _ _)) le_rfl

/-- Upper jet of an old label, with the rebate tied to the height r of
the arriving label. The penalty δ is frozen for this jet. -/
theorem slope_price (hr : Reserve) (hV : V ∈ Ioc (0:ℝ) t)
    (hδ : δ/V ∈ Icc 0 (min (Real.log 2) (0.157*(1-V/t)/(V/t))))
    (ha : a ∈ Ioc (0:ℝ) t) (hr' : r ∈ Ioc (0:ℝ) t) :
    Grid.Ramp.Jet (fun s => price (Real.log s - δ/s - Real.log a)) V
      ((1 + δ/V + (V/t-1-Real.log (V/t)) +
        rebate (V/t) (-Real.log (V/t)+δ/V) (Real.log t-Real.log r))/V + (1/min a r - 1/t)) := by
  let u := fun s : ℝ => Real.log s - δ/s - Real.log a
  have hd := (price_deriv (u V)).comp V (arg_deriv hV.1 δ a)
  refine ⟨_, _, hd.hasDerivWithinAt, ?_, rfl, .of_forall (fun _ => le_rfl)⟩
  rw [add_mul, one_mul]
  exact (add_le_add le_rfl (old_charge hr hV hδ ha hr')).trans_eq (by ring)

end JointEntropy.Hex
