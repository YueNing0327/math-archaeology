import JointEntropy.AdaptivePoint
import JointEntropy.AdaptiveCash

/-! Use one integrable income, not a maximum of expectations. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Adaptive
variable {d m : ℕ} {p : ℝ} {c : Pt d}

def fraction (p : ℝ) (c : Pt d) (j : Fin d) := ∫ u in unit d, coeff p c u j

private theorem coeff_integrable (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    IntegrableOn (fun u => coeff p c u j) (unit d) := by
  refine (unit_integrable (show Continuous (fun _ : Pt d => (1:ℝ)) from continuous_const)).integrable.mono_nonneg
    (coeff_measurable hp c j).aestronglyMeasurable
    (.of_forall fun u => (coeff_bounds p hc u j).1)
    (.of_forall fun u => (coeff_bounds p hc u j).2)

theorem fraction_sum [NeZero d] (hp : 1 < p) (hc : ∀ j, 0 < c j) :
    ∑ j, fraction p c j = 1 := by
  unfold fraction
  rw [← integral_finsetSum _ fun j _ => (coeff_integrable hp (c := c) (fun i => (hc i).le) j).integrable]
  calc
    _ = ∫ _u in unit d, (1:ℝ) := by
      apply setIntegral_congr_fun (unit_measurable d)
      intro u hu
      have hz : 0 < powerSum p c u := Finset.sum_pos (fun j _ =>
        mul_pos (hc j) (Real.rpow_pos_of_pos (abs_pos.mpr (hu j (mem_univ j)).1.ne') _))
          Finset.univ_nonempty
      simp only [coeff, ← Finset.sum_div]
      exact div_self hz.ne'
    _ = 1 := by simp [Measure.real, unit_volume]

private theorem transfer_zero_power (hc : 0 ≤ c) {u : Pt d}
    (hz : powerSum p c u = 0) (j : Fin d) :
    qPart p c u j = 0 ∧ share p c u j = 0 ∧ coeff p c u j = 0 := by
  have h (k : Fin d) (_ : k ∈ Finset.univ) : 0 ≤ c k * |u k|^p :=
    mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)
  have hj : c j * |u j|^p = 0 :=
    le_antisymm ((Finset.single_le_sum h (Finset.mem_univ j)).trans_eq hz)
      (h j (Finset.mem_univ j))
  simp only [qPart, share, coeff, hj, zero_div, zero_mul, and_self]

set_option maxHeartbeats 650000 in
theorem transfer_mean (w : Plan) (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (x : Cell d m) (X Y : ℝ)
    (h : ∀ z : ℝ, 0 < z → ∃ η : ℝ, 0 ≤ η ∧ 0 ≤ X-midShortH p z*Y+
      D₀ w η p z*(frac (line E j x))^2-H₂ w η p z*gridT2 p E v j x+
      S w η p z*depth E v j x) :
    0 ≤ qMean p c j*X - qHat p c j*Y + (1-w.α)*zeroMarginal p c j*(frac (line E j x))^2 +
      w.α*w.A*(fraction p c j*depth E v j x + collected p (zoom p c w.A) E v j x) -
      partMean p c j*depth E v j x := by
  let V := depth E v j x
  let M := (frac (line E j x))^2
  let b := zoom p c w.A
  have hb := zoom_nonneg p hc w.pos
  have hmean : 0 ≤ ∫ u in unit d, qPart p c u j*X - (share p c u j / gamma p)*Y +
      (1-w.α)*(coeff p c u j * (powerSum p c u)^(1/p))*M +
      w.α*w.A*(coeff p c u j*V + coeff p b u j*income p (powerSum p b u) E v j x) -
      coeff p c u j*disc p (powerSum p c u)*V := by
    apply setIntegral_nonneg (unit_measurable d)
    intro u _
    rcases (powerSum_nonneg p hc u).eq_or_lt with hz | hz
    · obtain ⟨hq, hs, hw⟩ := transfer_zero_power hc hz.symm j
      simp [hq,hs,hw,b,coeff_zoom p c w.pos]
    have hq : 0 ≤ qPart p c u j :=
      mul_nonneg (mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (add_nonneg zero_le_one hz.le) _)
    obtain ⟨η,hη,he⟩ := h _ (Real.rpow_pos_of_pos hz _)
    have h₁ := (Narrow.transfer_point ⟨w.α,1,w.A,w.ratio,zero_lt_one,w.pos⟩ hp hz j).1
    have h₂ := charge_point w hp hc hz hη j E v x
    dsimp only [M,V,b] at h₂ ⊢
    linarith only [mul_le_mul_of_nonneg_left he hq, h₂, congrArg (· * Y) h₁]
  have hX := (qPart_integrable hp hc j).integrable.mul_const X
  have hY := ((share_integrable hp hc j).integrable.div_const (gamma p)).mul_const Y
  have hM := ((zeroMarginal_integrable hp hc j).integrable.const_mul ((1-w.α):ℝ)).mul_const M
  have hV := (coeff_integrable hp hc j).integrable.mul_const V
  have hi := (collected_integrable hp hb E v j x).integrable
  have hR := (hV.fun_add hi).const_mul (w.α*w.A)
  have hL := (partMean_integrable hp hc j).integrable.mul_const V
  rw [integral_sub (((hX.sub' hY).fun_add hM).fun_add hR) hL,
    integral_add ((hX.sub' hY).fun_add hM) hR, integral_add (hX.sub' hY) hM,
    integral_sub hX hY, integral_const_mul, integral_add hV hi] at hmean
  simp only [integral_mul_const, integral_const_mul, integral_div] at hmean
  exact hmean

end JointEntropy.Grid.Adaptive
