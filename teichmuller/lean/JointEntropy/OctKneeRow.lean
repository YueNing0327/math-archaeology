import JointEntropy.OctBudgetDefs

import JointEntropy.CutPsi

/-! Both nonzero endpoints in eight-small.md have the same scalar
proof. We use the exact tilted minimum of cutPsi, without restricting the
row length or dropping the extra logarithmic term at the knee. -/

namespace JointEntropy.Oct
open Set

variable {h x l s X c p z b : ℝ}

/-- Keep the logarithmic correction even if it does not vanish, and use
the same rescaled length in both the positive price and the entropy. -/
theorem knee_identity (hl : 0 < l) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    deleteRow 0.613 h s l (x*l) =
      (1-h) + U h x * (cutPsi 1.613 (l / Real.exp (2*Real.log 2*x)) - 1) +
        (s-extraKnee h x)*(x*l) := by
  have hx0 := hx.1
  have hx1 : 0 < 1-x := by linarith only [hx.2]
  have htime : 2*Real.log 2*(x*l)/l = 2*Real.log 2*x := by field_simp
  rw [deleteRow, htime, mul_div_cancel_right₀ _ hl.ne',
    show 1+(0.613:ℝ) = 1.613 by norm_num, show l-x*l = (1-x)*l by ring,
    cutPsi, psi, psi, psi, Real.log_mul hx1.ne' hl.ne',
    Real.log_div hl.ne' (Real.exp_pos _).ne', Real.log_exp, neg_sub]
  unfold U extraKnee
  field_simp
  ring

/-- The endpoint condition bounds the exact minimum of the tilted
potential, including the zero-tilt case. -/
private theorem knee_tilt (hh : 0 ≤ h) (ha : 0 < 1-h) (hx : 0 < x) (hl : 0 < l)
    (hX : 0 < X) (hc : 0 ≤ c) (hd : W h x * Real.log (U h x / X) ≤ c) :
    0 ≤ X + U h x * (cutPsi 1.613 (l / Real.exp (2*Real.log 2*x)) - 1) + c*(x*l) := by
  have hm := add_pos_of_pos_of_nonneg ha (mul_nonneg hh hx.le)
  have hu : 0 < U h x := mul_pos hm (Real.exp_pos _)
  have hw : 0 < W h x := div_pos (mul_pos (by norm_num) hm) hx
  have he : U h x * Real.exp (-c / W h x) ≤ X := by
    rw [mul_comm, ← le_div_iff₀ hu, ← Real.le_log_iff_exp_le (div_pos hX hu),
      div_le_iff₀ hw, Real.log_div hX.ne' hu.ne']
    rw [Real.log_div hu.ne' hX.ne'] at hd
    linarith only [hd]
  let k := c*x*Real.exp (2*Real.log 2*x)
  have ht : 0 ≤ l / Real.exp (2*Real.log 2*x) := by positivity
  have hk : k * (l / Real.exp (2*Real.log 2*x)) = c*(x*l) := by unfold k; field_simp
  have hr : -k/(1.613 * U h x) = -c/W h x := by
    unfold k U W
    field_simp
  have hb := cutPsi_lower (by norm_num : (1:ℝ) ≤ 1.613) hu
    (show 0 ≤ k by unfold k; positivity) ht
  rw [hr, hk] at hb
  linarith only [hb, he]

/-- An endpoint certificate at any 0 < x ≤ 1/2 settles the corresponding
row. The cap in the old/new matching charge is the geometric A₀, not the
physical height multiplier. The 0.006 chord reserve from claim is retained. -/
theorem knee_row (hp : 1 < p) (hz : 0 < z) (ha : 0 < 1-H₁ p z) (hD : 0 ≤ D p z)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (he : Endpoint p z b x) :
    0.006*H₁ p z*(x*l) ≤ D p z*b + rowCost p z b l (x*l) := by
  have hr : 0 < rho := by
    unfold rho
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have hcap : 0 ≤ cap rho b := le_min
    (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
    (price_nonneg ⟨hb.1.le, hb.2⟩)
  unfold Endpoint at he
  dsimp only at he
  obtain ⟨hc, hd⟩ := max_le_iff.mp he
  have hh : 0 ≤ H₁ p z := by
    rw [H₁, (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  have ht := knee_tilt hh ha hx.1 hl
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hD hb.1.le))
    (add_nonneg hc (mul_nonneg ha.le hcap)) (sub_le_iff_le_add.mp hd)
  have hmin : min l (A₀*(x*l)) = min (1/x) A₀ * (x*l) := by
    rw [min_mul_of_nonneg _ _ (mul_nonneg hx.1.le hl.le),
        ← mul_assoc (1/x) x l, one_div, inv_mul_cancel₀ hx.1.ne', one_mul]
  rw [rowCost, knee_identity hl hx, hmin]
  unfold claim at ht
  linarith only [ht]

end JointEntropy.Oct

