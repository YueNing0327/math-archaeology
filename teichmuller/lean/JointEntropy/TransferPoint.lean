import JointEntropy.TransferDefs
import JointEntropy.TransferZoom

/-! Recover the physical pointwise coefficients from the four middle-range
prices. Only the positive total power is required; a single coordinate's
contribution may vanish. -/
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ}

private theorem transfer_discount {Z : ℝ} (hZ : 0 < Z) (p : ℝ) :
    (1 + 1/Z)^gamma p = Z^(1/p) / (Z * disc p Z) := by
  have hpow : Z^gamma p = Z / Z^(1/p) := by
    rw [gamma, Real.rpow_sub hZ, Real.rpow_one]
  rw [show 1 + 1/Z = (1+Z)/Z by field_simp; ring,
    Real.div_rpow (by positivity) hZ.le, hpow, disc, Real.rpow_neg (by positivity)]
  field_simp

private theorem transfer_ratio {a Z : ℝ} (hp : 1 < p) (ha : 0 < a) (hZ : 0 < Z) :
    (Z * disc p Z) * ((1 + 1/Z) / (1 + (a/Z^(1/p))^p))^gamma p =
      a * (Z/a^p * disc p (Z/a^p)) := by
  have hp0 := zero_lt_one.trans hp
  have hap := Real.rpow_pos_of_pos ha p
  have hz := Real.rpow_pos_of_pos hZ (1/p)
  have hz' : (Z^(1/p))^p = Z := by
    rw [one_div, Real.rpow_inv_rpow hZ.le hp0.ne']
  have hdiv : (a/Z^(1/p))^p = 1/(Z/a^p) := by
    rw [Real.div_rpow ha.le hz.le, hz', one_div, inv_div]
  have hroot : (Z / a^p)^(1/p) = Z^(1/p)/a := by
    rw [Real.div_rpow hZ.le hap.le, one_div, Real.rpow_rpow_inv ha.le hp0.ne']
  have hdisc : 0 < disc p Z := by unfold disc; positivity
  have hd' : 0 < disc p (Z/a^p) := by unfold disc; positivity
  rw [hdiv, Real.div_rpow (by positivity) (by positivity), transfer_discount hZ,
    transfer_discount (div_pos hZ hap), hroot]
  field_simp

theorem transfer_point {c u : Pt d} (hp : 1 < p) (hZ : 0 < powerSum p c u) (j : Fin d) :
    let z := (powerSum p c u)^(1/p)
    let b := zoom p c (0.818*11.48)
    let Q := qPart p c u j
    Q*midShortH p z = share p c u j / gamma p ∧
    Q*midShortH₂ p z = 0.52*11.48*(share p b u j / gamma p) ∧
    Q*midShortD p z = 0.48*coeff p c u j*z + 0.52*(0.818*11.48)*qPart p b u j ∧
    Q*midShortS p z = coeff p c u j*(0.52*11.48*disc p (powerSum p b u)-disc p (powerSum p c u)) := by
  let Z := powerSum p c u
  let z := Z^(1/p)
  let a : ℝ := 0.818*11.48
  let b := zoom p c a
  let w := coeff p c u j
  have ha : 0 < a := by unfold a; norm_num
  have hap := Real.rpow_pos_of_pos ha p
  have hp0 := zero_lt_one.trans hp
  have hγ := gamma_pos hp
  have hz : z^p = Z := by unfold z; rw [one_div, Real.rpow_inv_rpow hZ.le hp0.ne']
  have hb : powerSum p b u = Z/a^p := powerSum_zoom p c a u
  have hc : coeff p b u j = w := by
    rw [coeff, hb]
    change c j/a^p * |u j|^p / (Z/a^p) = c j * |u j|^p / Z
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hap.ne']
  have hZ' : 0 < Z := hZ
  have hd : 0 < disc p Z := by unfold disc; positivity
  have hq : qPart p c u j = w * (Z * disc p Z) := by
    rw [← mul_assoc, show w * Z = c j * |u j|^p from div_mul_cancel₀ _ hZ.ne']
    rfl
  have hq' : qPart p b u j = w * (Z/a^p * disc p (Z/a^p)) := by
    rw [← hc, ← hb, ← mul_assoc, coeff, div_mul_cancel₀ _ (show 0 < powerSum p b u by
      rw [hb]; positivity).ne']
    rfl
  have hr : midShortR p z = disc p Z := by rw [midShortR, hz]; rfl
  have hr' : midShortRΛ p z = disc p (Z/a^p) := by rw [midShortRΛ, hz]; rfl
  have hQ : midShortQ p z = Z * disc p Z := by rw [midShortQ, hz, hr]
  have hΓ : midShortGamma p = gamma p := rfl
  change qPart p c u j * midShortH p z = w * (1-disc p Z) / gamma p ∧
    qPart p c u j * midShortH₂ p z =
      0.52*11.48*(coeff p b u j * (1-disc p (powerSum p b u)) / gamma p) ∧
    qPart p c u j * midShortD p z = 0.48*w*z + 0.52*a*qPart p b u j ∧
    qPart p c u j * midShortS p z = w * (0.52*11.48*disc p (powerSum p b u)-disc p Z)
  rw [hq, hq', hc, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [midShortH, hr, hQ, hΓ]
    field_simp
  · rw [midShortH₂, hr', hQ, hΓ]
    field_simp
  · rw [midShortD, hz, hΓ, mul_assoc, mul_add, mul_left_comm (Z * disc p Z) (1-0.52),
      mul_left_comm (Z * disc p Z) 0.52, transfer_ratio hp ha hZ',
      transfer_discount hZ', mul_div_cancel₀ _ (mul_pos hZ' hd).ne']
    unfold z
    ring
  · rw [midShortS, hr, hr', hQ]
    field_simp

end JointEntropy.Grid
