import JointEntropy.LowDefs

/-! The two premiums on opposite half-lines use a single slope budget.
The estimates include the degenerate tariff F = 1. -/

noncomputable section
namespace JointEntropy.Low
open Set

variable (P : Tariff) {x y u v t T f : ℝ}

theorem B_zero (ht : t ≤ 0) : P.B t = 0 := P.zero ht

theorem B_continuous : Continuous P.B :=
  continuous_iff_continuousAt.mpr fun x => (P.diff x).continuousAt

private theorem B_secant (h : x ≤ y) :
    P.slope x * (y-x) ≤ P.B y - P.B x ∧
    P.B y - P.B x ≤ P.slope y * (y-x) := by
  rcases h.eq_or_lt with h | h
  · simp [h]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope P.B P.slope h
    (B_continuous P).continuousOn (fun u _ => P.diff u)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (P.mono ht.1.le) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (P.mono ht.2.le) (sub_nonneg.mpr h.le)⟩

theorem B_support (x y : ℝ) : P.slope x * (y-x) ≤ P.B y - P.B x := by
  rcases le_total x y with h | h
  · exact (B_secant P h).1
  linarith only [(B_secant P h).2]

theorem B_mono : Monotone P.B := by
  intro x y h
  exact sub_nonneg.mp ((mul_nonneg (P.bound x).1 (sub_nonneg.mpr h)).trans (B_secant P h).1)

theorem B_nonneg (t : ℝ) : 0 ≤ P.B t := by
  rcases le_total t 0 with ht | ht
  · exact (P.zero ht).ge
  exact (P.zero le_rfl).symm.trans_le (B_mono P ht)

theorem B_slope (hxy : x ≤ y) : P.B y - P.B x ≤ (P.F-1)*(y-x) :=
  (B_secant P hxy).2.trans (mul_le_mul_of_nonneg_right (P.bound y).2 (sub_nonneg.mpr hxy))

theorem price_deriv (t : ℝ) : HasDerivAt (price P) (1+offset P t) t := by
  have h := hasDerivAt_id' t
  have hp := positivePrice_hasDerivAt P.lower t
  have hn := (P.diff (-t)).comp t h.neg
  convert ((h.const_add 1).add hp).sub hn using 1
  · rfl
  · unfold offset
    ring

theorem price_extra (t : ℝ) : offset P t ∈ Icc (0:ℝ) (P.F-1) := by
  have hp := positiveSlope_mem P.lower t
  have hn := P.bound (-t)
  unfold offset
  rcases le_total t 0 with ht|ht
  · have h := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    rw [positiveSlope, max_eq_right h, min_eq_right (sub_nonneg.mpr P.lower), zero_add]
    exact hn
  rw [P.flat (neg_nonpos.mpr ht), add_zero]
  exact hp

theorem price_continuous : Continuous (price P) :=
  continuous_iff_continuousAt.mpr fun t => (price_deriv P t).continuousAt

theorem price_mono : Monotone (price P) := by
  intro u v h
  exact sub_le_sub (add_le_add (add_le_add_right h 1) (positivePrice_mono P.lower h))
    (B_mono P (neg_le_neg h))

theorem price_zero : price P 0 = 1 := by
  simp [price, P.zero (le_rfl : (0:ℝ) ≤ 0)]

theorem price_slope_le (huv : u ≤ v) : price P v - price P u ≤ P.F * (v-u) := by
  rcases huv.eq_or_lt with h | h
  · simp [h]
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (price P) (fun t => 1+offset P t) h
    (price_continuous P).continuousOn (fun u _ => price_deriv P u)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact mul_le_mul_of_nonneg_right (by linarith only [(price_extra P t).2]) (sub_nonneg.mpr h.le)

theorem price_lower (hT : 0 ≤ T) : price P u - P.F*T ≤ price P (u-T) := by
  linarith only [price_slope_le P (sub_le_self u hT)]

theorem abs_price_le (u : ℝ) : |price P u| ≤ 1 + 3*|u| := by
  have hzero := price_zero P
  have hF := mul_le_mul_of_nonneg_right P.upper (abs_nonneg u)
  rw [abs_le]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h] at hF ⊢
    constructor <;> linarith only [h, hF, hzero, price_mono P h, price_slope_le P h]
  rw [abs_of_nonneg h] at hF ⊢
  constructor <;> linarith only [h, hF, hzero, price_mono P h, price_slope_le P h]

theorem mid_original_price_le (hT : 0 ≤ T) (U : ℝ) :
    price P (U-T) ≤ 1+U+positivePrice P.F U-T := by
  unfold price
  have hp := positivePrice_mono P.lower (sub_le_self U hT)
  linarith only [hp, B_nonneg P (-(U-T))]

theorem B_log_le (hf : 0 < f) :
    f * P.B (Real.log f) ≤ (P.F-1) * cutPsi P.F f := by
  rcases le_total f 1 with h | h
  · rw [P.zero (Real.log_nonpos hf.le h), mul_zero]
    exact mul_nonneg (sub_nonneg.mpr P.lower) (cutPsi_nonneg P.lower hf.le)
  rw [cutPsi_right P.lower h, psi]
  have he := P.exp (Real.log f)
  rw [Real.exp_neg, Real.exp_log hf] at he
  calc
    _ ≤ f*((P.F-1)*(Real.log f-1+f⁻¹)) := mul_le_mul_of_nonneg_left he hf.le
    _ = (P.F-1)*(1-f+f*Real.log f) := by field_simp; ring

theorem mid_first_price_ge (hf : 0 < f) (hT : 0 ≤ T) :
    1-f*price P (-Real.log f-T) ≤ P.F*(cutPsi P.F f + f*T) := by
  have hd := price_lower (u := -Real.log f) P hT
  have hb := B_log_le P hf
  unfold price at hd ⊢
  rw [neg_neg] at hd
  unfold cutPsi psi at hb ⊢
  linarith only [hb, mul_le_mul_of_nonneg_left hd hf.le]

end JointEntropy.Low
end
