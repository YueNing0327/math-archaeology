import JointEntropy.ThreeVolume
import JointEntropy.ThreeMix

/-! The tangential rectangle inequality from the constant-height kernel
test, including height zero for the additional wall. No second partial
derivatives of a weight are needed. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Three

variable {m : ℕ} [NeZero m] {p : ℝ} {a : Table 3}

theorem const_projection {c : Pt 1} (hp : 1 < p) (hc : 0 ≤ c) (D : Window m)
    (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    gMean p c * (t*seats (base D i)) +
      qMean p c 0 * projMass (base D i) 0 ≤ graphPay p c (base D i) (fun _ => t) := by
  have h := second_projection hp hc (base D i) (fun _ => t) (fun _ => ht)
  have he (E : Set (Cell 1 m)) : blockVolume E (fun _ => t) = t * seats E := by
    simp only [blockVolume, seats, weightSum_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  simpa only [he, constant_T2, Finset.sum_const_zero, mul_zero, sub_zero, Fin.sum_univ_one]
    using h

theorem flat_bound (ha : Positive a) (hp : 1 < p)
    (k : Fin 3) (i : Fin 2) (D : Window m) {t : ℝ} (ht : 0 ≤ t) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    fullScale a k i p * ((1-θ)*(gMean p b*(t * seats (base D i))) +
      θ*(gMean p b * seats (base D i)) + qMean p b 0 * projMass (base D i) 0) ≤
      flat (tangentFee a p k i) i D t := by
  intro θ b
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have hθ := tilt_mem hc (crossIndex k i)
  have hb : 0 ≤ b := merged_nonneg hc _
  have hL : 0 ≤ fullScale a k i p :=
    mul_nonneg (Real.rpow_nonneg (ha _ _).le _) (boost_pos p hc _).le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hL) (flat_mix ha hp k i D ht)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (const_projection hp hb D i ht) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (const_projection hp hb D i zero_le_one) hθ.1)
  exact le_trans (le_of_eq (by dsimp only [θ,b]; ring)) h

private theorem width_price {c : Pt 2} (hp : 1 < p) (hc : 0 ≤ c) (l : Fin 2)
    {L V W : ℝ} (hv : V ≤ L) (hw : W ≤ L) :
    let b := merged c l
    let θ := tilt c l
    gMean p c * V + 2*qMean p c l*L + qMean p c (l.succAbove 0)*W ≤
      boost p c l * ((1-θ)*(gMean p b*V) + θ*(gMean p b*L) + qMean p b 0*W) := by
  have hmono := merge_mono hp hc l
  have h := merge_balance (qMean_pos p hc l)
    (fun j => mul_nonneg (boost_pos p hc l).le (qMean_pos p (merged_nonneg hc l) j))
    (tilt_mem hc l) (merge_mean hp hc l) hmono.1 hmono.2 hv (le_refl L)
    (C := fun _ => W) (M := fun _ => W) (fun _ => le_rfl) (fun _ => hw)
  simp only [Fin.sum_univ_one] at h
  exact h.trans_eq (by ring)

private theorem charge_factor {x : ℝ} (hx : 0 < x) (s g t q w b y : ℝ) :
    x*(b*y)*(s*g+2*(s*t)*(w/x)+s*q*(w*y/x)) =
    s*(g*(x*(b*y))+2*t*(w*(b*y))+q*(w*(b*y^2))) := by
  field_simp

private theorem mix_factor (s b a g q w x y z : ℝ) :
    s*(b*((1-a)*(g*(x*y))+a*(g*(w*y))+q*(w*z))) =
    s*b*((1-a)*(g*(x*y))+a*(g*y)+q*z) +
      (w-1)*(s*b*((1-a)*(g*(0*y))+a*(g*y)+q*z)) := by ring

theorem side_flat (ha : Positive a) (hp : 1 < p) (k : Fin 3) (i : Fin 2)
    {D : Window m} (hv : valid D) :
    sideCharge a p k i D ≤ flat (tangentFee a p k i) i D (frac (D i)) +
      (count (D i)-1)*flat (tangentFee a p k i) i D 0 := by
  have hcnt : 1 ≤ count (D i) := by unfold count; split <;> norm_num
  have hcnt' := zero_le_one.trans hcnt
  have hd : 0 < frac (D i) := div_pos (Nat.cast_pos.mpr
    ((Set.ncard_pos (D i).toFinite).mpr (hv i).1)) (Nat.cast_pos.mpr (NeZero.pos m))
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have h₀ : rectVol D ≤ count (D i) * seats (base D i) := by
    rw [← vol_mul D i]
    exact mul_le_mul_of_nonneg_right ((frac_mem _).2.trans hcnt) (seats_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (proj_seats (base D i) 0) hcnt'
  have hs : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have h2 := mul_le_mul_of_nonneg_left (width_price hp hc (crossIndex k i) h₀ h₁) hs
  have h3 := add_le_add (flat_bound ha hp k i D hd.le)
    (mul_le_mul_of_nonneg_left (flat_bound ha hp k i D le_rfl) (sub_nonneg.mpr hcnt))
  refine Eq.trans_le ?_ (h2.trans (Eq.trans_le ?_ h3))
  · simp only [sideCharge, edgeMean_eq ha hp (axis k i), cross_marginal ha hp k i,
      show axis k (opposite i) = side k i 0 from rfl, side_marginal ha hp k i 0,
      ← vol_mul D i, base_mass, base_vol]
    exact charge_factor hd (selfScale a k i p) (gMean p (core a k i))
      (qMean p (core a k i) (crossIndex k i)) (qMean p (core a k i) ((crossIndex k i).succAbove 0))
      (count (D i)) (m:ℝ) (frac (D (opposite i)))
  · rw [← vol_mul D i]
    exact mix_factor (selfScale a k i p) (boost p (core a k i) (crossIndex k i))
      (tilt (core a k i) (crossIndex k i)) (gMean p (baseCoeff a k i))
      (qMean p (baseCoeff a k i) 0) (count (D i)) (frac (D i)) (seats (base D i))
      (projMass (base D i) 0)

end JointEntropy.Grid.Three
