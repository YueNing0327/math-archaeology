import JointEntropy.OctBudgetDefs
import JointEntropy.OctTallDefs

/-! Physical and high-scale coefficients for dimension eight. The scale
in x is 0.695·11.63, while the physical height still uses 11.63. -/
namespace JointEntropy.Oct
open Set Tall
variable {p z x₀ : ℝ}

private theorem gamma_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (t^p)^gamma p = t^p/t := by
  rw [← Real.rpow_mul ht.le, gamma, mul_sub, mul_one,
    mul_one_div_cancel hp.ne', Real.rpow_sub_one ht.ne']

private theorem discount_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (1+1/t^p)^gamma p = (1+t^p)^gamma p / (t^p/t) := by
  have ht' := Real.rpow_pos_of_pos ht p
  rw [show 1+1/t^p = (1+t^p)/t^p by field_simp; ring,
    Real.div_rpow (by positivity) ht'.le, gamma_power hp ht]

/-- The h₂ and s prices are computed using v, not v/η. The same four
coefficients occur on either side of the split z = 2.5. -/
theorem coefficients_eq (hp : 1 < p) (hz : 0 < z) :
    H₁ p z = h p z ∧ H₂ p z = h₂ p z ∧
    Oct.D p z = Tall.D p z ∧ S p z = s p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one hp0).mpr (by simpa))
  have hX : 0 < X p z := by unfold X tau; positivity
  have hxp : 0 < x p z := by unfold x; positivity
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hq : 1 / midShortQ p z = X p z / z := by
    change 1/(z^p*(1+z^p)^(-gamma p)) = X p z / z
    rw [X, ht, discount_power hp0 hz, Real.rpow_neg (by positivity)]
    field_simp
  have hr : midShortR p z / midShortQ p z = tau p z := by
    have hr₀ : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ, ht]
    field_simp
  have hrΛ : gross p z = R p z := by
    change (1 + z^p/(0.695*11.63:ℝ)^p)^(-gamma p) = R p z
    rw [R, x, Real.div_rpow (by norm_num) hz.le, one_div, inv_div]
  have hR : R p z = x p z / (0.695*11.63/z) / (1+x p z)^gamma p := by
    rw [R, x, Real.rpow_neg (by positivity),
      discount_power hp0 (by positivity : 0 < 0.695*11.63/z), inv_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1-midShortR p z)/(gamma p*midShortQ p z) = _
    rw [mul_comm (gamma p), ← div_div, sub_div, hr, hq]
    rfl
  · change 0.55*11.63*(1-gross p z)/(gamma p*midShortQ p z) = _
    rw [hrΛ, mul_comm (gamma p), ← div_div, div_eq_mul_one_div
      (0.55*11.63*(1-R p z)), hq, h₂]
    field_simp
  · unfold Oct.D Tall.D Y X
    rw [ht, Real.div_rpow (by positivity) (by positivity)]
    change 0.45*(1+1/z^p)^gamma p +
      0.55*((1+1/z^p)^gamma p / (1+x p z)^gamma p) = _
    ring
  · rw [S, sub_div, hr, hrΛ, div_eq_mul_one_div (0.55*11.63*R p z), hq, s]
    rw [hR, Y]
    field_simp

theorem physical_signs (hp : 1 < p) (hz : 0 < z) :
    0 ≤ H₁ p z ∧ 0 ≤ H₂ p z ∧ 0 ≤ Oct.D p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < midShortGamma p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hR : 0 < midShortR p z := by unfold midShortR; positivity
  have hQ : 0 < midShortQ p z := by unfold midShortQ; positivity
  have h₁ : 0 ≤ 1-midShortR p z :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (Real.rpow_nonneg hz.le p)) (neg_nonpos.mpr hγ.le))
  have h₂ : 0 ≤ 1-gross p z := by
    unfold gross
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hγ.le))
  unfold H₁ midShortH H₂ Oct.D
  exact ⟨div_nonneg h₁ (mul_pos hγ hQ).le, by positivity, by positivity⟩

private theorem factor_mono {y r : ℝ} (hr : r ≤ 1) (hx : 0 < x₀) (hxy : x₀ ≤ y) :
    x₀ / (1+x₀)^r ≤ y / (1+y)^r := by
  have hy := hx.trans_le hxy
  have h₁ : 1 ≤ (1+y)/(1+x₀) :=
    (one_le_div (by positivity : 0 < 1+x₀)).mpr (add_le_add_right hxy _)
  have h₂ : (1+y)/(1+x₀) ≤ y/x₀ := by
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith only [hxy]
  have h := (Real.rpow_le_self_of_one_le h₁ hr).trans h₂
  rw [Real.div_rpow (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hx] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm x₀]
  exact h

theorem tall_s_lower (hp : 1 < p) (hz : 0 < z) (hx : 0 < x₀) (hx' : x₀ ≤ x p z) :
    0.55/0.695 * X p z * x₀ / (1+x₀)^gamma p - tau p z ≤ s p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : gamma p ≤ 1 := sub_le_self _ (by positivity)
  have hX : 0 < X p z := by unfold X tau; positivity
  unfold s Y
  refine sub_le_sub ?_ le_rfl
  calc
    _ = 0.55/0.695 * X p z * (x₀ / (1+x₀)^gamma p) := by ring
    _ ≤ 0.55/0.695 * X p z * (x p z / (1+x p z)^gamma p) :=
      mul_le_mul_of_nonneg_left (factor_mono hγ hx hx') (by positivity)
    _ = _ := by ring

theorem tall_tau_eq (_hp : 1 < p) (hz : 0 < z) :
    tau p z = x p z / (0.695*11.63:ℝ)^p := by
  unfold tau x
  rw [show 0.695*11.63/z = 0.695*11.63*(1/z) by ring,
    Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel_left₀ _ (by positivity)]

theorem tall_z_inv (hp : 1 < p) (hz : 2.5 ≤ z) :
    1/z = min (1/2.5) ((x p z)^(1/p)/(0.695*11.63)) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hp0 := zero_lt_one.trans hp
  have h : (x p z)^(1/p)/(0.695*11.63) = 1/z := by
    rw [x, one_div p, Real.rpow_rpow_inv (by positivity) hp0.ne']
    field_simp
  rw [h, min_eq_right (one_div_le_one_div_of_le (by norm_num) hz)]

/-- The entire finite height strip stays within the dyadic certificate
domain. Integer seventh powers suffice at both endpoints. -/
theorem tall_x_bounds (hp : p ∈ Icc (1:ℝ) 7) (hz : z ∈ Icc (2.5:ℝ) 64) :
    x p z ∈ Icc (1/(2:ℝ)^22) (2^16) := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  have lo : 0.695*11.63/64 ≤ 0.695*11.63/z :=
    div_le_div_of_nonneg_left (by norm_num) hz0 hz.2
  have hi : 0.695*11.63/z ≤ 0.695*11.63/2.5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz.1
  constructor
  · calc
      _ ≤ (0.695*11.63/64:ℝ)^(7:ℝ) := by norm_num
      _ ≤ (0.695*11.63/64:ℝ)^p :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp.2
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) lo hp0
  · calc
      _ ≤ (0.695*11.63/2.5:ℝ)^p := Real.rpow_le_rpow (by positivity) hi hp0
      _ ≤ (0.695*11.63/2.5:ℝ)^(7:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.2
      _ ≤ _ := by norm_num

theorem tall_x_range (hp : p ∈ Icc (6.696:ℝ) 6.697) (hz : z ∈ Icc (2.5:ℝ) 64) :
    x p z ∈ Icc (1/(2:ℝ)^22) (2^16) :=
  tall_x_bounds ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hz

private theorem adjacent (x : ℝ) (k : ℕ) (hx : 1 ≤ x) (hk : x ≤ 2^(k+1)) :
    ∃ j : ℕ, j < k+1 ∧ x ∈ Icc (2^j) (2^(j+1)) := by
  induction k with
  | zero => exact ⟨0,by decide,by simpa only [pow_zero] using hx,hk⟩
  | succ k ih =>
    rcases le_total x (2^(k+1)) with h | h
    · obtain ⟨j,hj,hs⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩
    · exact ⟨k+1,by omega,h,hk⟩


/-- The closed dyadic cells are indexed 0 through 37, with denominator
2^22. No claim about the interval inequalities inside a cell is needed. -/
theorem tall_x_cell (hp : p ∈ Icc (6.696:ℝ) 6.697) (hz : z ∈ Icc (2.5:ℝ) 64) :
    ∃ j : Fin 38, x p z ∈ Icc (2^j.val/4194304) (2^(j.val+1)/4194304) := by
  obtain ⟨h₁, h₂⟩ := tall_x_range hp hz
  obtain ⟨j, hj, hl, hr⟩ := adjacent (x p z*4194304) 37
    (by linarith only [h₁]) (by norm_num; linarith only [h₂])
  exact ⟨⟨j,hj⟩, (div_le_iff₀ (by norm_num : (0:ℝ) < 4194304)).mpr hl,
    (le_div_iff₀ (by norm_num : (0:ℝ) < 4194304)).mpr hr⟩

end JointEntropy.Oct
