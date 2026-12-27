import JointEntropy.HexLargeDefs
import JointEntropy.CutPsi

/-! six-large.md §3: the good row and the zero endpoint of a bad row.
The denominator in the tilted minimum is positive by the price check;
we never divide by the physical length of a possibly empty row. -/

namespace JointEntropy.Hex

variable {b h D s J e g md mg l : ℝ}

/-- Above unit length the exponential bound on the negative price
leaves a multiple of ψ. Below unit length that price is zero. -/
theorem retained_cap (hl : 0 ≤ l) : retained l ≤ 2.0472 * cutPsi 2.0472 l := by
  have hψ := cutPsi_nonneg (by norm_num : (1:ℝ) ≤ 2.0472) hl
  unfold retained
  rcases le_total l 1 with h | h
  · rw [sixNegative_of_nonpos (Real.log_nonpos hl h), mul_zero, add_zero]
    exact le_mul_of_one_le_left hψ (by norm_num)
  have h₀ := zero_lt_one.trans_le h
  have he := negative_exp (Real.log l)
  rw [Real.exp_neg, Real.exp_log h₀] at he
  rw [cutPsi_right (by norm_num) h, psi]
  linarith only [mul_le_mul_of_nonneg_left he hl, mul_inv_cancel₀ h₀.ne']

/-- The exact increasing tilt uses 1-h on lengths up to one. On the
other side the untilted remainder is already nonnegative. -/
theorem good_row (hc : RowCheck b h D s J e g md mg) (hl : 0 ≤ l) :
    b*g ≤ original b md mg l 0 - h*retained l + b*e*l := by
  have ha : 0 < 1-h := by linarith only [hc.hh,hc.ha]
  have hbe := mul_nonneg hc.hb.1.le hc.he.1
  have hpay (x : ℝ) (hx : 0 ≤ x) :
      b*g ≤ (1-h)*cutPsi 2.0472 x + b*e*x := by
    have ht := cutPsi_lower (by norm_num : (1:ℝ) ≤ 2.0472) ha hbe hx
    rw [neg_div] at ht
    exact hc.paid.trans ht
  have he : original b md mg l 0 = cutPsi 2.0472 l := by simp [original,cutPsi]
  rw [he]
  rcases le_total l 1 with hx | hx
  · rw [retained, sixNegative_of_nonpos (Real.log_nonpos hl hx), mul_zero, add_zero]
    linarith only [hpay l hl]
  · have h1 := hpay 1 zero_le_one
    rw [cutPsi_right (by norm_num) le_rfl, psi_one, mul_zero, zero_add, mul_one] at h1
    have hn := mul_nonneg hc.ha.le (cutPsi_nonneg (by norm_num : (1:ℝ) ≤ 2.0472) hl)
    linarith only [h1, hn, le_mul_of_one_le_right hbe hx,
      mul_le_mul_of_nonneg_left (retained_cap hl) hc.hh]

private theorem boost_upper (hc : RowCheck b h D s J e g md mg) (u : ℝ) :
    boostPrice b md mg u ≤ positivePrice 2.0472 u + ((1-b)*mg+b*md) := by
  have hm : 0 ≤ md ∧ 0 ≤ mg := by
    rcases hc.hm with ⟨h,hg⟩ | ⟨h,hg⟩
    · exact ⟨hg.1.trans_eq h.symm, hg.1⟩
    · exact ⟨h.ge, hg.1⟩
  have ht (x : ℝ) (hx : 0 ≤ x) : max (positivePrice 2.0472 u) x ≤
      positivePrice 2.0472 u + x :=
    max_le (le_add_of_nonneg_right hx)
      (le_add_of_nonneg_left (positivePrice_nonneg (by norm_num) u))
  unfold boostPrice
  linarith only [mul_le_mul_of_nonneg_left (ht mg hm.2) (sub_nonneg.mpr hc.hb.2),
    mul_le_mul_of_nonneg_left (ht md hm.1) hc.hb.1.le]

private theorem down_tilt {q a k : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hk : k ≤ a*Real.log (1+q/a)) (hl : 0 ≤ l) :
    0 ≤ q + a*cutPsi 2.0472 l - k*l := by
  have h1 : 1 ≤ 1+q/a := le_add_of_nonneg_right (div_nonneg hq ha.le)
  have ht := cutPsi_upper (by norm_num : (1:ℝ) ≤ 2.0472) ha
    (mul_nonneg ha.le (Real.log_nonneg h1)) hl
  rw [mul_div_cancel_left₀ _ ha.ne', Real.exp_log (zero_lt_one.trans_le h1),
    show a*(1-(1+q/a)) = -q by field_simp; ring] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hk hl]

/-- Pay the zero endpoint with the two unspent premiums, without
using the positive extra credit from the good rows. -/
theorem bad_zero (hc : RowCheck b h D s J e g md mg) (hl : 0 ≤ l) :
    0 ≤ D*b+(1-b)*g+badNet b h s J e md mg l 0 := by
  have hu := down_tilt hc.ha (mul_nonneg hc.hD.1 hc.hb.1.le) hc.zero hl
  have hr := mul_le_mul_of_nonneg_left (retained_cap hl) hc.hh
  have hb := mul_le_mul_of_nonneg_left (boost_upper hc (-Real.log l)) hl
  simp only [badNet, zero_div, mul_zero, add_zero, sub_zero]
  unfold cutPsi at hu hr
  linarith only [hu, hr, hb, mul_nonneg (sub_nonneg.mpr hc.hb.2) hc.hg.1]

end JointEntropy.Hex

