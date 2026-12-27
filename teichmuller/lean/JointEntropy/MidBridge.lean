import JointEntropy.MidShare
import JointEntropy.MidShortTail
import JointEntropy.MidTallTail
import JointEntropy.Demand

/-! Algebraic interface between the physical height coefficients and the
scaled coordinates used by the middle-dimensional interval checks. -/

namespace JointEntropy
open MidTall
variable {p z : ℝ}

private theorem mid_gamma_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (t^p)^gamma p = t^p/t := by
  rw [← Real.rpow_mul ht.le, gamma, mul_sub, mul_one,
    mul_one_div_cancel hp.ne', Real.rpow_sub_one ht.ne']

private theorem mid_discount_power {t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (1+1/t^p)^gamma p = (1+t^p)^gamma p / (t^p/t) := by
  have ht' := Real.rpow_pos_of_pos ht p
  rw [show 1+1/t^p = (1+t^p)/t^p by field_simp; ring,
    Real.div_rpow (by positivity) ht'.le, mid_gamma_power hp ht]

/-- The h₂ and s prices are computed using v, not v/η. The same four
coefficients occur on either side of the split z = 2.05. -/
theorem mid_coefficients_eq (hp : 1 < p) (hz : 0 < z) :
    midShortH p z = h p z ∧ midShortH₂ p z = h₂ p z ∧
    midShortD p z = D p z ∧ midShortS p z = s p z := by
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one hp0).mpr (by simpa))
  have hX : 0 < X p z := by unfold X tau; positivity
  have hxp : 0 < x p z := by unfold x; positivity
  have ht : tau p z = 1 / z^p := by rw [tau, Real.div_rpow zero_le_one hz.le, Real.one_rpow]
  have hq : 1 / midShortQ p z = X p z / z := by
    change 1/(z^p*(1+z^p)^(-gamma p)) = X p z / z
    rw [X, ht, mid_discount_power hp0 hz, Real.rpow_neg (by positivity)]
    field_simp
  have hr : midShortR p z / midShortQ p z = tau p z := by
    have hr₀ : 0 < midShortR p z := by unfold midShortR; positivity
    rw [midShortQ, ht]
    field_simp
  have hrΛ : midShortRΛ p z = R p z := by
    change (1 + z^p/(0.818*11.48:ℝ)^p)^(-gamma p) = R p z
    rw [R, x, Real.div_rpow (by norm_num) hz.le, one_div, inv_div]
  have hR : R p z = x p z / (0.818*11.48/z) / (1+x p z)^gamma p := by
    rw [R, x, Real.rpow_neg (by positivity),
      mid_discount_power hp0 (by positivity : 0 < 0.818*11.48/z), inv_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1-midShortR p z)/(gamma p*midShortQ p z) = _
    rw [mul_comm (gamma p), ← div_div, sub_div, hr, hq]
    rfl
  · change 0.52*11.48*(1-midShortRΛ p z)/(gamma p*midShortQ p z) = _
    rw [hrΛ, mul_comm (gamma p), ← div_div, div_eq_mul_one_div
      (0.52*11.48*(1-R p z)), hq, h₂]
    field_simp
  · unfold midShortD D Y X
    rw [ht, Real.div_rpow (by positivity) (by positivity)]
    change (1-0.52)*(1+1/z^p)^gamma p +
      0.52*((1+1/z^p)^gamma p / (1+x p z)^gamma p) = _
    ring
  · rw [midShortS, sub_div, hr, hrΛ, div_eq_mul_one_div (0.52*11.48*R p z), hq, s]
    rw [hR, Y]
    field_simp

/-- The exact three-entry upper envelope used by unified_mid.py. The domain
is 0 < b ≤ B. Only the affine entry is evaluated at the zero endpoint. -/
noncomputable def midEnvelope (F a D N B : ℝ) : ℝ :=
  let A₀ := 2*Real.log 2/0.173
  let y := min B (2*N*a / ((F*(1+a)-2*N)*D))
  max 0 (max (max (demand F a 0 - A₀*N) (demand F a (D*B) - A₀*N*(1-B)))
    (demand F a (D*y) + 2*N*Real.log y))

variable {F a₀ D₀ N₀ a' D' N' B b : ℝ}

/-- A cell can use lower bounds on a,D,N. The factor 1+a is changed in
lockstep with a. No relationship to 11.48 is imposed on the overlap price. -/
theorem mid_envelope_sound (hF : 1 ≤ F) (ha₀ : 0 < a₀) (hD₀ : 0 < D₀) (hN₀ : 0 < N₀)
    (hw : 2*N₀ < F*(1+a₀)) (ha : a₀ ≤ a') (hD : D₀ ≤ D') (hN : N₀ ≤ N')
    (hb : b ∈ Set.Ioc (0:ℝ) B) (hB : B ≤ 1) :
    max 0 (demand F a' (D'*b) -
      N'*min (2*Real.log 2/0.173*(1-b)) (-2*Real.log b)) ≤ midEnvelope F a₀ D₀ N₀ B := by
  have hb1 := hb.2.trans hB
  have hwidth : b ∈ Set.Icc (0:ℝ) B := ⟨hb.1.le, hb.2⟩
  have hcost := (demand_mono_q hF (ha₀.trans_le ha) (mul_nonneg hD₀.le hb.1.le)
    (mul_le_mul_of_nonneg_right hD hb.1.le)).trans
    (demand_mono_a hF ha₀ ha (mul_nonneg hD₀.le hb.1.le))
  have hcap : 0 ≤ min (2*Real.log 2/0.173*(1-b)) (-2*Real.log b) :=
    le_min (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by norm_num))) (by norm_num)) (sub_nonneg.mpr hb1))
      (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hb.1.le hb1))
  have hline := affine_branch (K := 2*Real.log 2/0.173*N₀) hF ha₀ hD₀.le le_rfl hwidth
  simp only [mul_zero, sub_zero, mul_one] at hline
  have hpeak := logBranch_peak hF ha₀ hD₀.le le_rfl hN₀ hw le_rfl hwidth hb.1 hB
  have hstat : 0 ≤ min B (2*N₀*a₀ / ((F*(1+a₀)-2*N₀)*D₀)) :=
    le_min (hb.1.le.trans hb.2) (div_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hw.le) hD₀.le))
  simp only [peak, ite_eq_right hD₀.not_ge, add_zero, sub_zero, max_eq_right hstat,
    logBranch, mul_zero] at hpeak
  unfold midEnvelope
  dsimp only
  apply max_le_max le_rfl
  refine (sub_le_sub hcost (mul_le_mul_of_nonneg_right hN hcap)).trans ?_
  rw [mul_min_of_nonneg _ _ hN₀.le, sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_min
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact le_max_of_le_left (by linarith only [hline])
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact le_max_of_le_right (by linarith only [hpeak])

/-- High-tail budget restated entirely in the original physical coefficients
from ten-small §1. In this range the conservative single N branch suffices. -/
theorem mid_tall_physical (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hz : 32 ≤ z)
    (hF : F ∈ Set.Icc (1:ℝ) 1.431) (hpair : F ≤ 1.377 ∨ 6 ≤ p)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    let a := 1-F*midShortH p z
    let N := 1-9/8*F*midShortH p z - 0.81*midShortH₂ p z
    max 0 (demand F a (midShortD p z*b) - N*cap (rate 0.173) b) ≤ midShortS p z := by
  obtain ⟨hh, hh₂, hD, hs⟩ :=
    mid_coefficients_eq (by linarith only [hp.1] : 1 < p) (by linarith only [hz] : 0 < z)
  obtain ⟨_, _, _, _, _, hrate, _⟩ := mid_caps
  rw [hh, hh₂, hD, hs, cap, price, hrate]
  exact mid_tall_tail hp hz hF hpair hb

/-- Compact low strip: the external obligations are lower bounds on a,D,
and the three-entry envelope. No b remains in these obligations. -/
theorem mid_short_cell {M loss : ℝ}
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (ha₀ : 0 < a₀) (hD₀ : 0 < D₀) (ha : a₀ ≤ 1-midShortH p z) (hD : D₀ ≤ midShortD p z)
    (hw : 2*a₀ < (1+M)*(1+a₀))
    (hc : midEnvelope (1+M) a₀ D₀ a₀ 1 ≤ midShortS p z-midShortJ p z M loss)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    let a := 1-midShortH p z
    max 0 (demand (1+M) a (midShortD p z*b) - a*cap (rate 0.173) b) ≤
      midShortS p z-midShortJ p z M loss := by
  have hF : 1 ≤ 1+M := by rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨_, _, _, _, _, hrate, _⟩ := mid_caps
  rw [cap, price, hrate]
  exact (mid_envelope_sound hF ha₀ hD₀ ha₀ hw ha hD ha hb le_rfl).trans hc

/-- Compact high strip: two envelope checks with the same F,a₀,D₀.
For b ≤ 1/4 use N, otherwise L. The extra retention test is needed in
the entropy allocation, not for maximizing these two scalar branches. -/
theorem mid_tall_cell {L₀ : ℝ} (hF : 1 ≤ F) (ha₀ : 0 < a₀) (hD₀ : 0 < D₀)
    (hN₀ : 0 < N₀) (hL₀ : 0 < L₀) (ha : a₀ ≤ a F p z) (hD : D₀ ≤ D p z)
    (hN : N₀ ≤ N F p z) (hL : L₀ ≤ L F p z)
    (hwN : 2*N₀ < F*(1+a₀)) (hwL : 2*L₀ < F*(1+a₀))
    (hc : max (midEnvelope F a₀ D₀ N₀ (1/4)) (midEnvelope F a₀ D₀ L₀ 1) ≤ s p z)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    let J := if b ≤ 1/4 then N F p z else L F p z
    max 0 (demand F (a F p z) (D p z*b) - J*cap (rate 0.173) b) ≤ s p z := by
  obtain ⟨_, _, _, _, _, hrate, _⟩ := mid_caps
  rw [cap, price, hrate]
  dsimp only
  split
  · rename_i hb'
    exact (mid_envelope_sound hF ha₀ hD₀ hN₀ hwN ha hD hN
      ⟨hb.1, hb'⟩ (by norm_num)).trans ((max_le_iff.mp hc).1)
  · exact (mid_envelope_sound hF ha₀ hD₀ hL₀ hwL ha hD hL hb le_rfl).trans ((max_le_iff.mp hc).2)

end JointEntropy
