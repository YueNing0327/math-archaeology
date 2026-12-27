import JointEntropy.OctBudgetDefs

/-! The open small-price tail in eight-small.md §4. Apply the Bernoulli
bound to the derivative of the power gap, so no quadrature or positive
lower endpoint for z is needed. -/

noncomputable section
open Set
namespace JointEntropy.Oct

/-- A strict quadratic refinement of Bernoulli for the short-height window.
Bound the derivative by applying the usual Bernoulli inequality to the
numerator of (1+t)^(γ-1) = (1+t)^γ / (1+t). -/
private theorem short_rpow_gap {γ Z : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) 0.851) (hZ : Z ∈ Ioc (0:ℝ) (1/64)) :
    (1+Z)^γ < 1 + γ*(Z-Z^2/14) := by
  let f : ℝ → ℝ := fun t ↦ 1 + γ*(t-t^2/14) - (1+t)^γ
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (γ*(1-2*t/14) - γ*(1+t)^(γ-1)) t := by
    have hi := hasDerivAt_id' t
    have hr := ((hi.const_add (1:ℝ)).rpow_const (p := γ) (.inl (by dsimp; positivity)))
    have hp := ((hi.sub ((hi.pow 2).div_const 14)).const_mul γ).const_add (1:ℝ)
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

private theorem short_discount {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) :
    1 - γ*x ≤ (1+x)^(-γ) ∧ (1+x)^(-γ) ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hx)
    (neg_nonpos.mpr hγ)⟩
  rw [Real.rpow_def_of_pos (by positivity)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x)) hγ]


/-- Coefficient estimates in terms of Z and the auxiliary power B = Λ^p. -/
private theorem short_coefficients {γ Z B : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) 0.851) (hZ : Z ∈ Ioc (0:ℝ) (1/64)) (hB : 262144 ≤ B) :
    let r := (1+Z)^(-γ)
    let R := (1+Z/B)^(-γ)
    let q := Z*r
    let h := (1-r)/(γ*q)
    let h₂ := 0.55*11.63*(1-R)/(γ*q)
    let s := (0.55*11.63*R-r)/q
    0 ≤ h ∧ Z/14 < 1-h ∧ 5.39 < s*Z ∧ h₂ < 0.001 := by
  intro r R q h h₂ s
  have hg := hγ.1
  have hz := hZ.1
  have hb : 0 < B := by linarith only [hB]
  have hr : 1-γ*Z ≤ r ∧ r ≤ 1 := short_discount hg.le hz.le
  have hR : 1-γ*(Z/B) ≤ R ∧ R ≤ 1 := short_discount hg.le (by positivity)
  have hr' : 31/64 ≤ r := by
    linarith only [hr.1, mul_le_mul_of_nonneg_right hγ.2 hz.le, hZ.2]
  have hr0 : 0 < r := by linarith only [hr']
  have hq : 0 < q := mul_pos hz hr0
  have hB' : Z/B ≤ Z/262144 :=
    div_le_div_of_nonneg_left hz.le (by norm_num) hB
  have hR' : 0.999 < R := by
    linarith only [hR.1, mul_le_mul_of_nonneg_right hγ.2 (by positivity : 0 ≤ Z/B),
      hB', hZ.2]
  refine ⟨div_nonneg (sub_nonneg.mpr hr.2) (mul_pos hg hq).le, ?_, ?_, ?_⟩
  · have hrpow : r * (1+Z)^γ = 1 := by
      unfold r
      rw [Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    unfold h q
    rw [lt_sub_comm, div_lt_iff₀ (mul_pos hg hq)]
    linarith only [hrpow, mul_lt_mul_of_pos_left (short_rpow_gap hγ hZ) hr0]
  · unfold s q
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hz hr0)]
    linarith only [mul_le_mul_of_nonneg_left hr.2 hz.le,
      mul_lt_mul_of_pos_left hR' hz, hz]
  · unfold h₂ q
    rw [div_lt_iff₀ (mul_pos hg hq)]
    linarith only [hR.1, mul_le_mul_of_nonneg_left hB' hg.le,
      mul_le_mul_of_nonneg_left hr' (mul_pos hg hz).le, mul_pos hg hz]


variable {p z : ℝ}

/-- The *unscaled* physical factor 11.63 is present in the refund and
the price. Only the auxiliary power uses the factor 0.695. -/
theorem tail_coefficients (hp : p ∈ Icc (6.696:ℝ) 6.697)
    (hz : z ∈ Ioc (0:ℝ) (1/2)) :
    z^p ∈ Ioc (0:ℝ) (1/64) ∧
    0 ≤ H₁ p z ∧ z^p/14 < 1-H₁ p z ∧
    5.39 < S p z*z^p ∧ H₂ p z < 0.001 ∧
    J p z < 2.32 ∧ 0 ≤ D p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 := hz.1
  have hγ : midShortGamma p ∈ Ioc (0:ℝ) 0.851 := by
    unfold midShortGamma
    constructor
    · rw [sub_pos, div_lt_iff₀ hp0]
      linarith only [hp.1]
    · rw [sub_le_comm, le_div_iff₀ hp0]
      linarith only [hp.2]
  have hZ : z^p ∈ Ioc (0:ℝ) (1/64) :=
    ⟨Real.rpow_pos_of_pos hz0 _, mid_short_Z_ten (by linarith only [hp.1]) hz⟩
  have hB : 262144 ≤ (0.695*11.63:ℝ)^p := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hp.1] : (6:ℝ) ≤ p))
    norm_num
  obtain ⟨hh, ha, hs, hh₂⟩ := short_coefficients hγ hZ hB
  change z^p/14 < 1-H₁ p z at ha
  change H₂ p z < 0.001 at hh₂
  refine ⟨hZ, hh, ha, hs, hh₂, ?_, ?_⟩
  · unfold J
    linarith only [ha, hh₂, hZ.1]
  · unfold D
    positivity

end JointEntropy.Oct
