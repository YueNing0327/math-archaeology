import JointEntropy.TransferPoint
import JointEntropy.TransferZero

/-! The pointwise middle-range certificate is weighted *before* integrating:
only its physical, integrable coefficients enter the cube average. -/
noncomputable section
open MeasureTheory
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {c : Pt d}

def partMean (p : ℝ) (c : Pt d) (j : Fin d) :=
  ∫ u in unit d, coeff p c u j * disc p (powerSum p c u)

private theorem transfer_power_cont (hp : 1 < p) (c : Pt d) :
    Continuous (powerSum p c) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((continuous_apply j).abs.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))

private theorem coeff_times_integrable (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d)
    {f : Pt d → ℝ} (hf : Continuous f) (hn : ∀ u, 0 ≤ f u) :
    IntegrableOn (fun u => coeff p c u j * f u) (unit d) := by
  refine (unit_integrable hf).integrable.mono_nonneg
    ((coeff_measurable hp c j).mul hf.measurable).aestronglyMeasurable
    (.of_forall fun u => mul_nonneg (coeff_bounds p hc u j).1 (hn u))
    (.of_forall fun u => mul_le_of_le_one_left (hn u) (coeff_bounds p hc u j).2)

theorem partMean_integrable (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    IntegrableOn (fun u => coeff p c u j * disc p (powerSum p c u)) (unit d) := by
  have hpos (u : Pt d) := add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc u)
  exact coeff_times_integrable hp hc j
    ((continuous_const.add (transfer_power_cont hp c)).rpow_const fun u => Or.inl (hpos u).ne')
    (fun u => Real.rpow_nonneg (hpos u).le _)

theorem zeroMarginal_integrable (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    IntegrableOn (fun u => coeff p c u j * (powerSum p c u)^(1/p)) (unit d) :=
  coeff_times_integrable hp hc j
    ((transfer_power_cont hp c).rpow_const fun _ =>
      Or.inr (one_div_nonneg.mpr (zero_lt_one.trans hp).le))
    (fun u => Real.rpow_nonneg (powerSum_nonneg p hc u) _)

theorem coeff_zoom (p : ℝ) (c : Pt d) {a : ℝ} (ha : 0 < a) (u : Pt d) (j : Fin d) :
    coeff p (zoom p c a) u j = coeff p c u j := by
  rw [coeff, powerSum_zoom, zoom, div_mul_eq_mul_div,
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos ha p).ne', coeff]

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

theorem transfer_mean (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) (X Y M T V : ℝ)
    (h : ∀ u ∈ unit d, 0 < powerSum p c u →
      let z := (powerSum p c u)^(1/p)
      0 ≤ X - midShortH p z * Y + midShortD p z*M - midShortH₂ p z*T + midShortS p z*V) :
    let b := zoom p c (0.818*11.48)
    0 ≤ qMean p c j*X - qHat p c j*Y +
      (0.48*zeroMarginal p c j + 0.52*(0.818*11.48)*qMean p b j)*M -
      0.52*11.48*qHat p b j*T + (0.52*11.48*partMean p b j - partMean p c j)*V := by
  let a : ℝ := 0.818*11.48
  let b := zoom p c a
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 ≤ b := zoom_nonneg p hc ha
  have hmean : 0 ≤ ∫ u in unit d, qPart p c u j*X - (share p c u j / gamma p)*Y +
      (0.48*(coeff p c u j * (powerSum p c u)^(1/p)) + 0.52*a*qPart p b u j)*M -
      0.52*11.48*(share p b u j / gamma p)*T +
      (0.52*11.48*(coeff p b u j * disc p (powerSum p b u)) -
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
    obtain ⟨h₁, h₂, hD, hS⟩ := transfer_point hp hz j
    have hw := mul_nonneg hq (h u hu hz)
    rw [mul_add, mul_sub, mul_add, mul_sub,
      ← mul_assoc _ (midShortH _ _) _, ← mul_assoc _ (midShortD _ _) _,
      ← mul_assoc _ (midShortH₂ _ _) _, ← mul_assoc _ (midShortS _ _) _,
      h₁, hD, h₂, hS] at hw
    rw [coeff_zoom p c ha, ← mul_assoc 0.48, mul_left_comm (0.52*11.48) (coeff p c u j),
      ← mul_sub]
    exact hw
  have hX := (qPart_integrable hp hc j).integrable.mul_const X
  have hY := ((share_integrable hp hc j).integrable.div_const (gamma p)).mul_const Y
  have hM₁ := (zeroMarginal_integrable hp hc j).integrable.const_mul (0.48:ℝ)
  have hM₂ := (qPart_integrable hp hb j).integrable.const_mul (0.52*a)
  have hM := (hM₁.fun_add hM₂).mul_const M
  have hT := (((share_integrable hp hb j).integrable.div_const (gamma p)).const_mul
    (0.52*11.48:ℝ)).mul_const T
  have hV₁ := (partMean_integrable hp hb j).integrable.const_mul (0.52*11.48:ℝ)
  have hV₂ := (partMean_integrable hp hc j).integrable
  have hV := (hV₁.sub' hV₂).mul_const V
  rw [integral_add (((hX.sub' hY).fun_add hM).sub' hT) hV,
    integral_sub ((hX.sub' hY).fun_add hM) hT, integral_add (hX.sub' hY) hM, integral_sub hX hY,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_add hM₁ hM₂,
    integral_mul_const, integral_mul_const, integral_sub hV₁ hV₂] at hmean
  simp only [integral_const_mul, integral_div] at hmean
  exact hmean

end JointEntropy.Grid
