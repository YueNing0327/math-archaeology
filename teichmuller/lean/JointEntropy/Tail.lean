import JointEntropy.BudgetDefs
import JointEntropy.Price
import JointEntropy.Credit
import JointEntropy.Demand
import JointEntropy.Peak

/-! Seven-next §4: the two ranges in b for the tail z ≥ 20. The
coefficient estimates are separate from the maximization over b. -/
namespace JointEntropy

private theorem tail_rate : rate (1/6) ∈ Set.Ioc (0 : ℝ) (1/8) :=
  Set.Ioo_subset_Ioc_self (rate_strict_bounds ⟨le_rfl, by norm_num⟩)

private theorem tail_half_constant :
    demand 1.776 0.89 0.499 ≤ 2 * 0.88 * Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1+(0.89:ℝ))/(0.89+0.499))
  unfold demand
  linarith only [h, Real.log_two_gt_d9]

private theorem tail_zero_constant :
    demand 1.776 0.89 0 ≤ 3.52 := by
  have h := Real.log_le_sub_one_of_pos
    (by norm_num : 0 < ((1+(0.89:ℝ))/(0.89+0))/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  unfold demand
  linarith only [h, Real.log_two_lt_d9]

variable {a D b : ℝ}

private theorem tail_cap (ha : 0.89 ≤ a) (hD : 0.998 ≤ D)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/2)) :
    demand 1.776 a (D*b) ≤ min (0.88*(1-b)) 0.46 / rate (1/6) := by
  have hd : 0 ≤ D := by linarith only [hD]
  have hc : demand 1.776 a (D*b) ≤ 3.52 :=
    (demand_mono_q (by norm_num) (by linarith only [ha]) (by norm_num)
      (mul_nonneg hd hb.1.le)).trans
      ((demand_mono_a (by norm_num) (by norm_num) ha le_rfl).trans tail_zero_constant)
  apply hc.trans
  apply (le_div_iff₀ tail_rate.1).mpr
  apply le_min <;> linarith only [tail_rate.2, hb.2]

private theorem tail_credit_pool :
    0.18 ≤ (min 0.88 (0.46/(1-(1/2:ℝ))) +
      2 * rate (1/6) * 0.88 * Real.log (1/2) / (1-1/2)) / (1 + 2*rate (1/6)) := by
  have hr := tail_rate
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hr.1.le
  apply (le_div_iff₀ (by linarith only [hr.1])).mpr
  rw [show min (0.88:ℝ) (0.46 / (1-1/2)) = 0.88 by norm_num,
    show Real.log (1/2:ℝ) = -Real.log 2 by rw [one_div, Real.log_inv],
    show (1-1/2:ℝ) = 1/2 by norm_num]
  linarith only [h2, hr.2]

private theorem tail_credit_zero (ha : 0.89 ≤ a) (ha' : a ≤ 1)
    (hD : 0.998 ≤ D) :
    0.18 ≤ a * Real.log (1+D*(1/2)/a) / (1-1/2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hratio : 0.499 ≤ D * (1/2) / a :=
    (le_div_iff₀ ha0).mpr (by linarith only [ha', hD])
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1+0.499)
    (add_le_add_right hratio 1)
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((1+0.499:ℝ))⁻¹)
  rw [Real.log_inv] at h
  have hlow : (0.3:ℝ) ≤ Real.log (1+D*(1/2)/a) := by linarith only [h, hlog]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1-1/2)]
  linarith only [mul_le_mul_of_nonneg_left hlow ha0.le, ha]

private theorem tail_half_log (ha : 0.89 ≤ a)
    (hD : 0.998 ≤ D) (hD' : D ≤ 1.001) (hb : b ∈ Set.Ioc (0:ℝ) (1/2)) :
    demand 1.776 a (D*b) ≤ -2 * 0.88 * Real.log b := by
  have ha0 : 0 < a := by linarith only [ha]
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hw : 2 * 0.88 < 1.776 * (1+a) := by linarith only [ha]
  have hsign : 0 ≤ 2*0.88*(a+0) - (1.776*(1+a)-2*0.88)*(D-0)*(1/2) := by
    linarith only [mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr hw.le), ha]
  have hpeak := logBranch_right (by norm_num) ha0 hD0 le_rfl (by norm_num) hw
    hb.1 hb.2 (by norm_num) hsign
  have hhalf : demand 1.776 a (D*(1/2)) ≤ 2 * 0.88 * Real.log 2 :=
    (demand_mono_q (by norm_num) ha0 (by norm_num : (0:ℝ) ≤ 0.499)
      (by linarith only [hD] : 0.499 ≤ D*(1/2))).trans
      ((demand_mono_a (by norm_num) (by norm_num) ha (by norm_num)).trans tail_half_constant)
  simp only [logBranch, mul_zero, add_zero,
    show Real.log (1/2:ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hpeak
  linarith only [hhalf, hpeak]

private theorem tail_full_log (ha : 0.89 ≤ a)
    (hD : 0.998 ≤ D) (hD' : D ≤ 1.001) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    demand 1.776 a (D*b + (1-b)*refund 1.776 a 0.18) ≤
      demand 1.776 a D + -2 * 0.88 * Real.log b := by
  have ha0 : 0 < a := by linarith only [ha]
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hw : 2 * 0.88 < 1.776 * (1+a) := by linarith only [ha]
  have hsign : 0 ≤ 2*0.88*(a+0.095) - (1.776*(1+a)-2*0.88)*(D-0.095)*1 := by
    linarith only [mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr hw.le), ha]
  have hpeak := logBranch_right (by norm_num) ha0 hD0 (by norm_num) (by norm_num)
    hw hb.1 hb.2 le_rfl hsign
  simp only [logBranch, mul_one, sub_self, zero_mul, Real.log_one, mul_zero, add_zero] at hpeak
  have hg : 0.095 ≤ refund 1.776 a 0.18 :=
    le_trans (by norm_num [refund])
      (refund_mono (by norm_num) (by norm_num) ha (by norm_num))
  have hm := demand_mono_q (by norm_num : (1:ℝ) ≤ 1.776) ha0
    (add_nonneg (mul_nonneg hD0 hb.1.le)
      (mul_nonneg (sub_nonneg.mpr hb.2) (by norm_num : (0:ℝ) ≤ 0.095)))
    (add_le_add_right (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb.2)) _)
  linarith only [hm, hpeak]

/-- For every b>0 the two fixed choices e = 0 and e = .18 suffice
below and above 1/2 respectively. The only remaining comparison between
the physical coefficients is that of the endpoint b = 1. -/
theorem tail_b {a D s b : ℝ} (ha : 0.89 ≤ a) (ha' : a ≤ 1)
    (hD : 0.998 ≤ D) (hD' : D ≤ 1.001) (hs : 0 ≤ s)
    (hend : demand 1.776 a D ≤ s) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    let ρ := rate (1/6)
    let P := min (0.88*(1-b)) 0.46
    let J := min (-2*0.88*Real.log b) (P/ρ)
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1.776*a ∧ e*(1-b) ≤ (P-ρ*J)/(1+2*ρ) ∧
      e*(1-b) ≤ a*Real.log (1+D*b/a) ∧
      demand 1.776 a (D*b+(1-b)*refund 1.776 a e) ≤ s+J := by
  intro ρ P J
  have ha0 : 0 < a := by linarith only [ha]
  have hD0 : 0 ≤ D := by linarith only [hD]
  rcases le_total b (1/2) with h | h
  · have hb' : b ∈ Set.Ioc (0:ℝ) (1/2) := ⟨hb.1, h⟩
    obtain ⟨_, hcredit, hzero⟩ :=
      credit_zero tail_rate.1 (by norm_num : (0:ℝ) < 0.88) (by norm_num : (0:ℝ) < 0.46)
        ha0 hD0 hb
    refine ⟨0, le_rfl, by positivity, hcredit, hzero, ?_⟩
    have hJ : demand 1.776 a (D*b) ≤ J :=
      le_min (tail_half_log ha hD hD' hb') (tail_cap ha hD hb')
    simpa [refund] using (hJ.trans (le_add_of_nonneg_left hs))
  · obtain ⟨hJ, hcredit, hzero⟩ := credit_window tail_rate.1
      (by norm_num : (0:ℝ) < 0.88) (by norm_num : (0:ℝ) < 0.46) ha0 hD0
      (by norm_num : (1/2:ℝ) ∈ Set.Ioo 0 1) ⟨h, hb.2⟩ (by norm_num : (0:ℝ) ≤ 0.18)
      tail_credit_pool (tail_credit_zero ha ha' hD)
    refine ⟨0.18, by norm_num, by linarith only [ha], hcredit, hzero, ?_⟩
    change J = -2 * 0.88 * Real.log b at hJ
    rw [hJ]
    exact (tail_full_log ha hD hD' hb).trans (add_le_add_left hend _)

end JointEntropy

