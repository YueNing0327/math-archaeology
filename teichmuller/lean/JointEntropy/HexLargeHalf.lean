import JointEntropy.HexLargeDefs
import JointEntropy.HexSlope
import JointEntropy.CutPsi

/-! Six-large §3, the half-deletion endpoint. Use the two distinct
demand tests according to which floor of the boosted price is active. -/
open Set
namespace JointEntropy.Hex

variable {b h D s J e g md mg l t F q k : ℝ}

private theorem negative_paid (hF : 1 ≤ F) (hh : 0 ≤ h) (ha : 0 < 1-2.0472*h)
    (ht : 0 < t) :
    0 ≤ (1+(1-h))*cutPsi F t - h*t*sixNegative (Real.log t) := by
  have hc := cutPsi_nonneg hF ht.le
  rcases le_total t 1 with ht1 | ht1
  · rw [sixNegative_of_nonpos (Real.log_nonpos ht.le ht1), mul_zero, sub_zero]
    exact mul_nonneg (by linarith only [ha, hh]) hc
  have he := negative_exp (Real.log t)
  rw [Real.exp_neg, Real.exp_log ht] at he
  have hm : t * sixNegative (Real.log t) ≤ 1.0472*cutPsi F t := by
    rw [cutPsi_right hF ht1, psi]
    linarith only [mul_le_mul_of_nonneg_left he ht.le, mul_inv_cancel₀ ht.ne']
  linarith only [mul_le_mul_of_nonneg_left hm hh, mul_nonneg ha.le hc, hc]

private theorem demand_tests (hF : 1 ≤ F) (hh : 0 ≤ h) (ha : 0 < 1-2.0472*h)
    (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hk : demand F (1-h) q ≤ k) :
    F*(1-q) ≤ k ∧
      1-q ≤ (1+(1-h))*cutPsi F t + k*t - h*t*sixNegative (Real.log t) := by
  have hF0 := zero_lt_one.trans_le hF
  have hU : 0 < 1+(1-h) := by linarith only [ha,hh]
  have hY : 0 < 1-h+q := by linarith only [ha,hh,hq.1]
  rw [demand, Real.log_div hU.ne' hY.ne'] at hk
  have hlin : F*(1-q) ≤ k := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hY hU)
    rw [Real.log_div hY.ne' hU.ne'] at hlog
    have hunit : 1-q ≤ (1+(1-h)) * (Real.log (1+(1-h))-Real.log (1-h+q)) := by
      linarith only [mul_le_mul_of_nonneg_left hlog hU.le, mul_div_cancel₀ (1-h+q) hU.ne']
    exact (mul_le_mul_of_nonneg_left hunit hF0.le).trans (by rwa [← mul_assoc])
  have hk0 := (mul_nonneg hF0.le (sub_nonneg.mpr hq.2)).trans hlin
  refine ⟨hlin, ?_⟩
  rcases le_total t 1 with ht1 | ht1
  · have he : (1+(1-h))*Real.exp (-k/(F*(1+(1-h)))) ≤ 1-h+q := by
      rw [mul_comm, ← le_div_iff₀ hU, ← Real.le_log_iff_exp_le (div_pos hY hU),
        Real.log_div hY.ne' hU.ne', div_le_iff₀ (mul_pos hF0 hU)]
      linarith only [hk]
    rw [sixNegative_of_nonpos (Real.log_nonpos ht.le ht1), mul_zero, sub_zero]
    linarith only [cutPsi_lower hF hU hk0 ht.le, he]
  · linarith only [negative_paid hF hh ha ht, le_mul_of_one_le_right hk0 ht1,
      (le_mul_of_one_le_left (sub_nonneg.mpr hq.2) hF).trans hlin]

private theorem threshold {t : ℝ} (ht : 0 < t) (ht' : t ≤ 0.64) :
    0.115 ≤ positivePrice 2.0472 (-Real.log t) := by
  have hlog : Real.log (25/16) < 0.447 := by
    rw [show (25/16:ℝ) = 5^2/2^4 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_five_lt_d9, Real.log_two_gt_d9]
  have harg : Real.log (25/16) ≤ -Real.log t := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ ht).mpr (by linarith only [ht']))
  refine le_trans ?_ (positivePrice_mono (by norm_num) harg)
  rw [positivePrice, ite_eq_right (Real.log_pos (by norm_num : (1:ℝ) < 25/16)).not_ge,
    ite_eq_left (Real.log_le_log (by norm_num) (by norm_num : (25/16:ℝ) ≤ 2.0472)),
    Real.exp_log (by norm_num)]
  linarith only [hlog]

/-- The good-only price floor can exceed the unmodified price only on
rows of half-length greater than 0.64. -/
private theorem good_only (hb : b ∈ Ioc (0:ℝ) 1) (hmg : mg ≤ 0.115)
    (hh : 0 ≤ h) (ha : 0 < 1-2.0472*h) (ht : 0 < t)
    (hq : q ≤ 1-(1-b)/2) (hk : 2.0472*(1-q) ≤ k)
    (hact : positivePrice 2.0472 (-Real.log t) < mg) :
    1-q ≤ (1+(1-h))*cutPsi 2.0472 t + k*t -
      2*t*(boostPrice b 0 mg (-Real.log t) - positivePrice 2.0472 (-Real.log t)) -
      h*t*sixNegative (Real.log t) := by
  have ht' : 0.64 ≤ t :=
    le_of_not_gt fun hlt => hact.not_ge (hmg.trans (threshold ht hlt.le))
  have hpos := positivePrice_nonneg (by norm_num : (1:ℝ) ≤ 2.0472) (-Real.log t)
  have hb' := sub_nonneg.mpr hb.2
  have hcost : boostPrice b 0 mg (-Real.log t) - positivePrice 2.0472 (-Real.log t) ≤
      0.115*(1-b) := by
    rw [boostPrice, max_eq_right hact.le, max_eq_left hpos]
    linarith only [mul_le_mul_of_nonneg_right hmg hb', mul_nonneg hb' hpos]
  have hgap : 25/16*(1-q)+0.23*(1-b) ≤ k := by linarith only [hk,hq,hb']
  have hbase : 0 ≤ 1-q := by linarith only [hb',hq]
  linarith only [negative_paid (by norm_num : (1:ℝ) ≤ 2.0472) hh ha ht,
    mul_le_mul_of_nonneg_left hgap ht.le,
    mul_le_mul_of_nonneg_right ht' hbase, mul_le_mul_of_nonneg_left hcost ht.le]

private theorem half_test (hc : RowCheck b h D s J e g md mg) (ht : 0 < t) :
    1-(D*b+(1-b)*g) ≤ (1+(1-h))*cutPsi 2.0472 t + (s+J)*t -
      2*t*(boostPrice b md mg (-Real.log t) - positivePrice 2.0472 (-Real.log t)) -
      h*t*sixNegative (Real.log t) := by
  have hb := sub_nonneg.mpr hc.hb.2
  have hq' : D*b+(1-b)*g ≤ 1-(1-b)/2 := by
    linarith only [mul_le_of_le_one_left hc.hb.1.le hc.hD.2,
      mul_le_mul_of_nonneg_left hc.hg.2 hb]
  have hq : D*b+(1-b)*g ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg hc.hD.1 hc.hb.1.le) (mul_nonneg hb hc.hg.1),
      by linarith only [hb,hq']⟩
  have hf := demand_tests (by norm_num) hc.hh hc.ha hq ht hc.full
  have hpos := positivePrice_nonneg (by norm_num : (1:ℝ) ≤ 2.0472) (-Real.log t)
  rcases le_or_gt mg (positivePrice 2.0472 (-Real.log t)) with hmg | hmg
  · have hmd : md ≤ positivePrice 2.0472 (-Real.log t) := by
      rcases hc.hm with h | h
      · exact h.1.trans_le hmg
      · exact h.1.trans_le hpos
    rw [boostPrice, max_eq_left hmg, max_eq_left hmd]
    linarith only [hf.2]
  rcases hc.hm with hmode | hmode
  · have hh := demand_tests (F := 1) le_rfl hc.hh hc.ha hq ht
      (show demand 1 (1-h) (D*b+(1-b)*g) ≤ s+J-2*md by linarith only [hc.half])
    have he : cutPsi 1 t = psi t := by
      rcases le_total t 1 with h | h
      · simpa using cutPsi_left (le_refl (1:ℝ)) ht.le (by simpa using h)
      · exact cutPsi_right le_rfl h
    rw [he] at hh
    rw [boostPrice, max_eq_right hmg.le, hmode.1, max_eq_right hmg.le, cutPsi]
    rw [hmode.1] at hh
    linarith only [hh.2, mul_nonneg (mul_nonneg hc.hh ht.le) hpos]
  · rw [hmode.1]
    exact good_only hc.hb hmode.2.2 hc.hh hc.ha ht hq' hf.1 hmg

/-- At v = l/2 the logarithmic shift is exactly −log(l/2), the
compensating e-term vanishes, and either mode is paid by the two tests. -/
theorem bad_half (hc : RowCheck b h D s J e g md mg) (hl : 0 < l) :
    0 ≤ D*b+(1-b)*g+badNet b h s J e md mg l (l/2) := by
  have he : -Real.log l+2*Real.log 2*((l/2)/l) = -Real.log (l/2) := by
    rw [Real.log_div hl.ne' (by norm_num)]
    field_simp
    ring
  have ht := half_test hc (show 0 < l/2 by positivity)
  rw [badNet, he, show l-l/2 = l/2 by ring, retained]
  unfold cutPsi psi at ht ⊢
  rw [Real.log_div hl.ne' (by norm_num)] at ht ⊢
  linarith only [ht]

end JointEntropy.Hex
