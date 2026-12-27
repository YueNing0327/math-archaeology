import JointEntropy.SeptDefs

/-! Seven-next-small §5: the open tail in z uses only the self-coordinate
of the second payment. No lower cutoff on z or sampling of b is needed. -/
open Set
namespace JointEntropy.Sept
variable {p z b : ℝ}

/-- A strict quadratic refinement of Bernoulli for the short-height window.
Bound the derivative by applying the usual Bernoulli inequality to the
numerator of (1+t)^(γ-1) = (1+t)^γ / (1+t). -/
private theorem short_rpow_gap {γ Z : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) 0.86) (hZ : Z ∈ Ioc (0:ℝ) (1/128)) :
    (1+Z)^γ < 1 + γ*(Z-Z^2/16) := by
  let f : ℝ → ℝ := fun t ↦ 1 + γ*(t-t^2/16) - (1+t)^γ
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (γ*(1-2*t/16) - γ*(1+t)^(γ-1)) t := by
    have hi := hasDerivAt_id' t
    have hr := ((hi.const_add (1:ℝ)).rpow_const (p := γ) (.inl (by dsimp; positivity)))
    have hp := ((hi.sub ((hi.pow 2).div_const 16)).const_mul γ).const_add (1:ℝ)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul] using! hp.sub hr
  have hinc : StrictMonoOn f (Icc 0 Z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Z)
    · exact fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have ht0 := ht.1
    have ht1 := ht.2.trans_le hZ.2
    rw [(hd t ht0.le).deriv, ← mul_sub]
    refine mul_pos hγ.1 (sub_pos.mpr ?_)
    rw [Real.rpow_sub_one (by positivity), div_lt_iff₀ (by positivity)]
    have hpow := rpow_one_add_le_one_add_mul_self (s := t) (by linarith)
      hγ.1.le (by linarith only [hγ.2])
    linarith only [hpow, mul_le_mul_of_nonneg_right hγ.2 ht0.le,
      mul_lt_mul_of_pos_right ht1 ht0, ht0]
  have h := hinc (left_mem_Icc.mpr hZ.1.le) (right_mem_Icc.mpr hZ.1.le) hZ.1
  simpa [f, sub_pos] using h

private theorem tail_log {Z : ℝ} (hZ : Z ∈ Ioc (0:ℝ) (1/128)) :
    Z * Real.log (32/Z) ≤ 1/8 := by
  have h0 := hZ.1
  have hb : Real.log 1024 ≤ 7 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have ht := Real.log_le_sub_one_of_pos (show 0 < 32/Z/1024 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at ht
  have hmul := mul_le_mul_of_nonneg_left ht h0.le
  rw [mul_sub, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ h0.ne'] at hmul
  linarith only [hmul, mul_le_mul_of_nonneg_left hb h0.le, hZ.2]

private theorem tail_coefficients (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hz : z ∈ Ioc (0:ℝ) (1/2)) :
    z^p ∈ Ioc (0:ℝ) (1/128) ∧ 0 ≤ h p z ∧ z^p/16 < 1-h p z ∧
    6 < s p z*z^p ∧ 0 ≤ D p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 := hz.1
  have hγ : midShortGamma p ∈ Ioc (0:ℝ) 0.86 := by
    unfold midShortGamma
    constructor
    · rw [sub_pos, div_lt_iff₀ hp0]
      linarith only [hp.1]
    · rw [sub_le_comm, le_div_iff₀ hp0]
      linarith only [hp.2]
  have hZ : z^p ∈ Ioc (0:ℝ) (1/128) := by
    refine ⟨Real.rpow_pos_of_pos hz0 _, ?_⟩
    calc
      _ ≤ z^(7:ℝ) := Real.rpow_le_rpow_of_exponent_ge hz.1 (hz.2.trans (by norm_num))
        (by linarith only [hp.1])
      _ ≤ (1/2:ℝ)^(7:ℝ) := Real.rpow_le_rpow hz.1.le hz.2 (by norm_num)
      _ = _ := by norm_num
  have hr0 : 0 < midShortR p z := by unfold midShortR; positivity
  have hq : 0 < midShortGamma p * midShortQ p z := mul_pos hγ.1 (mul_pos hZ.1 hr0)
  refine ⟨hZ, ?_, ?_, ?_, by unfold D; positivity⟩
  · exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right hZ.1.le) (neg_nonpos.mpr hγ.1.le))) hq.le
  · have hrpow : midShortR p z * (1+z^p)^midShortGamma p = 1 := by
      rw [midShortR, Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    rw [h, midShortH, lt_sub_comm, div_lt_iff₀ hq, midShortQ]
    linarith only [hrpow, mul_lt_mul_of_pos_left (short_rpow_gap hγ hZ) hr0]
  · have hw : (z^p)^midShortGamma p = z^p/z := by
      rw [← Real.rpow_mul hz0.le, midShortGamma, mul_sub, mul_one,
        mul_one_div_cancel hp0.ne', Real.rpow_sub_one hz0.ne']
    have hx := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1/z^p)
      (le_add_of_nonneg_left zero_le_one) hγ.1.le
    rw [Real.div_rpow zero_le_one hZ.1.le, Real.one_rpow, hw, one_div, inv_div] at hx
    have hx' := (div_le_iff₀ hZ.1).mp hx
    rw [s, sub_mul, one_div, inv_mul_cancel₀ hZ.1.ne', div_mul_eq_mul_div,
      lt_sub_iff_add_lt, lt_div_iff₀ hz0]
    rw [one_div] at hx'
    linarith only [hx', hz0]

private theorem tail_j {x j : ℝ} (hh : h p z ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0.1:ℝ) (1/2)) (hj : j ≤ 3.334) : jCost p z x j ≤ 9 := by
  have hx0 : 0 < x := by linarith only [hx.1]
  have hlog : Real.log (1-x)+2*Real.log 2*x ≤ 1.4*x := by
    have h₁ := Real.log_nonpos (by linarith only [hx.2] : 0 ≤ 1-x) (sub_le_self _ hx0.le)
    linarith only [h₁, mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hx0.le, hx0]
  have he : 1.776*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x ≤ 2.5 := by
    rw [div_le_iff₀ hx0]
    linarith only [mul_le_mul_of_nonneg_left hlog
      (by linarith only [hx.2] : 0 ≤ 1-x), sq_nonneg x, hx0]
  rw [jCost]
  exact (mul_le_mul_of_nonneg_left (by linarith only [he,hj] :
    1+1/6+1.86*0.776+j+0.025+
    1.776*(1-x)*(Real.log (1-x)+2*Real.log 2*x)/x ≤ 9) hh.1).trans
    (mul_le_of_le_one_left (by norm_num) hh.2)

private theorem tail_endpoint {x j : ℝ} (hZ : z^p ∈ Ioc (0:ℝ) (1/128))
    (hh : 0 ≤ h p z) (ha : z^p/16 < 1-h p z) (hs : 6 < s p z*z^p)
    (hd : 0 ≤ D p z) (hb : b ∈ Ioc (0:ℝ) 1) (hx : x ∈ Icc (0.1:ℝ) (1/2))
    (hj : j ≤ 3.334) : Endpoint p z b x j := by
  let Z := z^p
  have h0 : 0 < Z := hZ.1
  have ha0 : 0 < 1-h p z := (by positivity : 0 < Z/16).trans ha
  have hj' := tail_j (show h p z ∈ Icc (0:ℝ) 1 from
    ⟨hh, by linarith only [ha0]⟩) hx hj
  have hx0 : 0 < x := by linarith only [hx.1]
  have hm : 0 < 1-h p z+h p z*x :=
    add_pos_of_pos_of_nonneg ha0 (mul_nonneg hh hx0.le)
  have hm1 : 1-h p z+h p z*x ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 hh, hh]
  have hw : 1.776*(1-h p z+h p z*x)/x ∈ Icc (0:ℝ) 18 :=
    ⟨by positivity, (div_le_iff₀ hx0).mpr (by linarith only [hm1, hx.1])⟩
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : (1-h p z+h p z*x)*Real.exp (2*Real.log 2*x) ≤ 2 := by
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hm1).trans ?_
    exact (Real.exp_le_exp.mpr (show 2*Real.log 2*x ≤ Real.log 2 by
      linarith only [mul_le_mul_of_nonneg_left hx.2 hc.le])).trans_eq (Real.exp_log (by norm_num))
  have hden : 0 < 1-h p z+D p z*b := add_pos_of_pos_of_nonneg ha0 (mul_nonneg hd hb.1.le)
  have harg : (1-h p z+h p z*x)*Real.exp (2*Real.log 2*x) / (1-h p z+D p z*b) ≤ 32/Z := by
    rw [div_le_div_iff₀ hden h0]
    linarith only [mul_le_mul_of_nonneg_right hu h0.le, ha, mul_nonneg hd hb.1.le]
  have ht : 0 ≤ Real.log (32/Z) :=
    Real.log_nonneg ((one_le_div h0).mpr (by linarith only [hZ.2]))
  have hl := Real.log_le_log (div_pos (mul_pos hm (Real.exp_pos _)) hden) harg
  have hcap : 0 ≤ cap (1/A₀) b := by
    unfold cap A₀
    exact le_min (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
      (price_nonneg (Ioc_subset_Icc_self hb))
  have hcredit := mul_nonneg ha0.le hcap
  have hbase : 18 ≤ s p z - jCost p z x j := by
    apply (mul_le_mul_iff_right₀ h0).mp
    unfold Z at *
    linarith only [mul_le_mul_of_nonneg_left hj' h0.le, hs, hZ.2]
  have hbudget : 18 * Real.log (32/Z) ≤ s p z - jCost p z x j := by
    apply (mul_le_mul_iff_right₀ h0).mp
    unfold Z at *
    linarith only [tail_log hZ, mul_le_mul_of_nonneg_left hj' h0.le, hs, hZ.2]
  refine max_le (le_trans (by norm_num) hbase) (max_le ?_ ?_)
  · refine (sub_le_self _ hcredit).trans ((sub_le_self _ ?_).trans (hw.2.trans hbase))
    exact mul_nonneg (by positivity) hden.le
  · exact (sub_le_self _ (mul_nonneg (by norm_num) hh)).trans
      ((sub_le_self _ hcredit).trans ((mul_le_mul_of_nonneg_left hl hw.1).trans
        ((mul_le_mul_of_nonneg_right hw.2 ht).trans hbudget)))

/-- Both nonzero endpoints of seven-next-small (7). -/
theorem short_tail (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hz : z ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioc (0:ℝ) 1) :
    Small p z b := by
  obtain ⟨hZ, hh, ha, hs, hd⟩ := tail_coefficients hp hz
  have hk : knee ∈ Icc (0.1:ℝ) (1/2) := by
    have hc : 0 < 1+12*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    unfold knee A₀
    constructor
    · rw [le_div_iff₀ hc]
      linarith only [Real.log_two_lt_d9]
    · rw [div_le_iff₀ hc]
      linarith only [Real.log_two_gt_d9]
  exact ⟨by linarith only [ha,hZ.1], tail_endpoint hZ hh ha hs hd hb hk le_rfl,
    tail_endpoint hZ hh ha hs hd hb (by norm_num) (by norm_num)⟩

end JointEntropy.Sept
