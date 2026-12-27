import JointEntropy.RefinedPoint
import JointEntropy.AdaptiveMean

open MeasureTheory Set
namespace JointEntropy.Grid.Refined
open JointEntropy.Grid.Adaptive (income Plan D₀ S collected_integrable fraction depth collected)
variable {d m : ℕ} {p : ℝ} {c : Pt d}
private theorem coeff_integrable (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    IntegrableOn (fun u => coeff p c u j) (unit d) := by
  refine (unit_integrable (show Continuous (fun _ : Pt d => (1:ℝ)) from continuous_const)).integrable.mono_nonneg
    (coeff_measurable hp c j).aestronglyMeasurable
    (.of_forall fun u => (coeff_bounds p hc u j).1)
    (.of_forall fun u => (coeff_bounds p hc u j).2)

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
    (h : ∀ z : ℝ, 0 < z → ∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt w η p z) K ∧ 0 ≤ X-midShortH p z*Y+
      D₀ w η p z*(frac (line E j x))^2-lossRate w p z*gridCharge K E v j x+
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
    obtain ⟨η,K,hη,hk,he⟩ := h _ (Real.rpow_pos_of_pos hz _)
    have h₁ := (Narrow.transfer_point ⟨w.α,1,w.A,w.ratio,zero_lt_one,w.pos⟩ hp hz j).1
    have h₂ := charge_point w hp hc hz hη j E v x hk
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

end JointEntropy.Grid.Refined
