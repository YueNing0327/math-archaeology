import JointEntropy.NarrowPoint

/-! The pointwise split certificate is weighted *before* integrating:
only its physical, integrable coefficients enter the cube average. -/
noncomputable section
open MeasureTheory
namespace JointEntropy.Grid.Narrow

variable {d : ℕ} {p : ℝ} {c : Pt d}

/-- At zero total power every coordinate contribution is zero. -/
private theorem transfer_zero_power (hc : 0 ≤ c) {u : Pt d}
    (hz : powerSum p c u = 0) (j : Fin d) :
    qPart p c u j = 0 ∧ share p c u j = 0 ∧ coeff p c u j = 0 := by
  have h (k : Fin d) (_ : k ∈ Finset.univ) : 0 ≤ c k * |u k|^p :=
    mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)
  have hj : c j * |u j|^p = 0 :=
    le_antisymm ((Finset.single_le_sum h (Finset.mem_univ j)).trans_eq hz)
      (h j (Finset.mem_univ j))
  simp only [qPart, share, coeff, hj, zero_div, zero_mul, and_self]

theorem transfer_mean (w : Split) (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) (X Y M T V : ℝ)
    (h : ∀ u ∈ unit d, 0 < powerSum p c u →
      let z := (powerSum p c u)^(1/p)
      0 ≤ X - midShortH p z * Y + D₀ w p z*M - H₂ w p z*T + S w p z*V) :
    let b := zoom p c (w.η*w.A)
    0 ≤ qMean p c j*X - qHat p c j*Y +
      ((1-w.α)*zeroMarginal p c j + w.α*(w.η*w.A)*qMean p b j)*M -
      w.α*w.A*qHat p b j*T + (w.α*w.A*partMean p b j - partMean p c j)*V := by
  let a : ℝ := w.η*w.A
  let b := zoom p c a
  have ha : 0 < a := mul_pos w.scale w.pos
  have hb : 0 ≤ b := zoom_nonneg p hc ha
  have hmean : 0 ≤ ∫ u in unit d, qPart p c u j*X - (share p c u j / gamma p)*Y +
      ((1-w.α)*(coeff p c u j * (powerSum p c u)^(1/p)) + w.α*a*qPart p b u j)*M -
      w.α*w.A*(share p b u j / gamma p)*T +
      (w.α*w.A*(coeff p b u j * disc p (powerSum p b u)) -
        coeff p c u j * disc p (powerSum p c u))*V := by
    apply setIntegral_nonneg (unit_measurable d)
    intro u hu
    rcases (powerSum_nonneg p hc u).eq_or_lt with hz | hz
    · have hz' : powerSum p b u = 0 := by rw [powerSum_zoom, ← hz, zero_div]
      obtain ⟨hq, hs, hw⟩ := transfer_zero_power hc hz.symm j
      obtain ⟨hq', hs', hw'⟩ := transfer_zero_power hb hz' j
      simp [hq, hs, hw, hq', hs', hw']
    have hq : 0 ≤ qPart p c u j :=
      mul_nonneg (mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (add_nonneg zero_le_one hz.le) _)
    obtain ⟨h₁, h₂, hD, hS⟩ := transfer_point w hp hz j
    have hw := mul_nonneg hq (h u hu hz)
    rw [mul_add, mul_sub, mul_add, mul_sub,
      ← mul_assoc _ (midShortH _ _) _, ← mul_assoc _ (D₀ _ _ _) _,
      ← mul_assoc _ (H₂ _ _ _) _, ← mul_assoc _ (S _ _ _) _,
      h₁, hD, h₂, hS] at hw
    rw [coeff_zoom p c ha, ← mul_assoc (1-w.α), mul_left_comm (w.α*w.A) (coeff p c u j),
      ← mul_sub]
    exact hw
  have hX := (qPart_integrable hp hc j).integrable.mul_const X
  have hY := ((share_integrable hp hc j).integrable.div_const (gamma p)).mul_const Y
  have hM₁ := (zeroMarginal_integrable hp hc j).integrable.const_mul ((1-w.α):ℝ)
  have hM₂ := (qPart_integrable hp hb j).integrable.const_mul (w.α*a)
  have hM := (hM₁.fun_add hM₂).mul_const M
  have hT := (((share_integrable hp hb j).integrable.div_const (gamma p)).const_mul
    (w.α*w.A:ℝ)).mul_const T
  have hV₁ := (partMean_integrable hp hb j).integrable.const_mul (w.α*w.A:ℝ)
  have hV₂ := (partMean_integrable hp hc j).integrable
  have hV := (hV₁.sub' hV₂).mul_const V
  rw [integral_add (((hX.sub' hY).fun_add hM).sub' hT) hV,
    integral_sub ((hX.sub' hY).fun_add hM) hT, integral_add (hX.sub' hY) hM, integral_sub hX hY,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_add hM₁ hM₂,
    integral_mul_const, integral_mul_const, integral_sub hV₁ hV₂] at hmean
  simp only [integral_const_mul, integral_div] at hmean
  exact hmean

end JointEntropy.Grid.Narrow
