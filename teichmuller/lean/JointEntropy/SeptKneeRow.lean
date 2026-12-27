import JointEntropy.SeptDefs
import JointEntropy.CutPsi
import JointEntropy.SeptKneeRowRefund

/-! Seven-next-small §4, the two nonzero endpoints. Keep the translated
positive price in the exact expansion; it supplies a refund on short rows.
The 0.025 reserve is for the chord error between these endpoints. -/

open Set
namespace JointEntropy.Sept

variable {p z b l x j : ℝ}

set_option maxHeartbeats 600000 in
/-- Exact form of (6), before charging the upper bound j on the move fee. -/
theorem knee_identity (p z b j : ℝ) (hl : 0 < l) (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    let a := 1-h p z
    let m := a+h p z*x
    let E := Real.exp (2*Real.log 2*x)
    let t := l/E
    let X := a+D p z*b
    let R := s p z-jCost p z x j + a*cap (1/A₀) b
    D p z*b+rowCost p z b l (x*l) - 0.025*h p z*(x*l) =
      X + (m*E)*(cutPsi 1.776 t - 1) + R*(x*l) +
        h p z*(x*l)*(positivePrice 1.776 (-Real.log t) -
          positivePrice 1.776 (-Real.log t-Real.log 2)) +
        h p z*(j*(x*l)-moveFee l (x*l)) := by
  have hx0 := hx.1
  have hx1 : 0 < 1-x := by linarith only [hx.2]
  dsimp only [rowCost, jCost, cutPsi, psi]
  rw [mul_div_cancel_right₀ _ hl.ne', show l-x*l = (1-x)*l by ring,
    Real.log_mul hx1.ne' hl.ne', Real.log_div hl.ne' (Real.exp_pos _).ne', Real.log_exp,
    show -(Real.log l - 2*Real.log 2*x) = -Real.log l + 2*Real.log 2*x by ring]
  field_simp
  ring

private theorem knee_tilt {m E X R : ℝ}
    (hm : 0 < m) (hE : 0 < E) (hx : 0 < x) (hl : 0 < l)
    (hX : 0 < X) (hr : 0 ≤ R) (hd : 1.776*m/x * Real.log (m*E/X) ≤ R) :
    0 ≤ X + (m*E)*(cutPsi 1.776 (l/E) - 1) + R*(x*l) := by
  have hu := mul_pos hm hE
  have hw : 0 < 1.776*m/x := by positivity
  have he : m*E * Real.exp (-R / (1.776*m/x)) ≤ X := by
    rw [mul_comm, ← le_div_iff₀ hu, ← Real.le_log_iff_exp_le (div_pos hX hu),
      div_le_iff₀ hw, Real.log_div hX.ne' hu.ne']
    rw [Real.log_div hu.ne' hX.ne'] at hd
    linarith only [hd]
  let k := R*x*E
  have hk : k*(l/E) = R*(x*l) := by unfold k; field_simp
  have hratio : -k/(1.776*(m*E)) = -R/(1.776*m/x) := by unfold k; field_simp
  have hb := cutPsi_lower (by norm_num : (1:ℝ) ≤ 1.776) hu
    (show 0 ≤ k by unfold k; positivity) (div_nonneg hl.le hE.le)
  rw [hratio, hk] at hb
  linarith only [hb, he]

private theorem knee_line {m E X R : ℝ}
    (hm : 0 < m) (hE : 0 < E) (hx : 0 < x) (hl : 0 < l)
    (hr : 0 ≤ R) (hd : 1.776*m/x - 1.776/(x*E)*X ≤ R)
    (ht : 1/1.776 ≤ l/E) :
    0 ≤ X + (m*E)*(cutPsi 1.776 (l/E) - 1) + R*(x*l) := by
  have h : 1.776*(m*E-X) ≤ R*(x*E) := by
    field_simp at hd
    linarith only [hd]
  have ht' := (le_div_iff₀ hE).mp ht
  have hu := mul_nonneg (mul_pos hm hE).le
    (cutPsi_nonneg (by norm_num : (1:ℝ) ≤ 1.776) (div_nonneg hl.le hE.le))
  linarith only [h, hu, mul_le_mul_of_nonneg_left ht' (mul_nonneg hr hx.le)]

private theorem knee_minimum {m E X R H : ℝ}
    (hm : 0 < m) (hE : 0 < E) (hx : 0 < x) (hl : 0 < l)
    (hX : 0 < X) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hline : 1.776*m/x - 1.776/(x*E)*X ≤ R)
    (hlog : 1.776*m/x * Real.log (m*E/X) ≤ R+0.20*H) :
    0 ≤ X + (m*E)*(cutPsi 1.776 (l/E) - 1) + R*(x*l) +
        H*(x*l)*(positivePrice 1.776 (-Real.log (l/E)) -
          positivePrice 1.776 (-Real.log (l/E)-Real.log 2)) := by
  have hxl := mul_nonneg hH (mul_nonneg hx.le hl.le)
  rcases le_total (l/E) (1/1.776) with ht | ht
  · have hrefund := mul_le_mul_of_nonneg_left (shift_refund (div_pos hl hE) ht) hxl
    have hb := knee_tilt hm hE hx hl hX (add_nonneg hR (mul_nonneg (by norm_num) hH)) hlog
    linarith only [hrefund, hb]
  · refine add_nonneg (knee_line hm hE hx hl hR hline ht) (mul_nonneg hxl ?_)
    exact sub_nonneg.mpr (positivePrice_mono (by norm_num)
      (sub_le_self _ (Real.log_nonneg (by norm_num))))

/-- Seven-next-small (7) pays a single row, retaining the full linear
reserve for the two chord comparisons. The coefficient j need only be
an upper bound at this particular endpoint. -/
theorem knee_row (hp : 1 < p) (hz : 0 < z) (ha : 0 < 1-h p z) (hD : 0 ≤ D p z)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (hx : x ∈ Ioc (0:ℝ) (1/2))
    (he : Endpoint p z b x j) (hmove : moveFee l (x*l) ≤ j*(x*l)) :
    0.025*h p z*(x*l) ≤ D p z*b + rowCost p z b l (x*l) := by
  have hh : 0 ≤ h p z := by
    rw [h, (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  have hA : 0 < A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  have hcap : 0 ≤ cap (1/A₀) b := le_min
    (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
    (price_nonneg (Ioc_subset_Icc_self hb))
  have hm := add_pos_of_pos_of_nonneg ha (mul_nonneg hh hx.1.le)
  have hX := add_pos_of_pos_of_nonneg ha (mul_nonneg hD hb.1.le)
  unfold Endpoint at he
  dsimp only at he
  obtain ⟨hs, hcost⟩ := max_le_iff.mp he
  obtain ⟨hline,hlog⟩ := max_le_iff.mp hcost
  apply sub_nonneg.mp
  rw [knee_identity p z b j hl hx]
  refine add_nonneg ?_ (mul_nonneg hh (sub_nonneg.mpr hmove))
  exact knee_minimum hm (Real.exp_pos _) hx.1 hl hX
    (add_nonneg hs (mul_nonneg ha.le hcap)) hh
    (sub_le_iff_le_add.mp hline) (by linarith only [hlog])

end JointEntropy.Sept
