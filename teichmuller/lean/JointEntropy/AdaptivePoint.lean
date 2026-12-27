import JointEntropy.AdaptiveIncome
import JointEntropy.NarrowPoint

/-! The cutoff may vary with the physical point and the line. We
use a single income, independent of that choice. At cutoff zero the
auxiliary total power vanishes and only the unscaled projection remains. -/

namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} {p η : ℝ}

private theorem scaled_power (w : Plan) (p : ℝ) (c u : Pt d) (hη : 0 ≤ η) :
    powerSum p (zoom p c w.A) u / η^p = powerSum p c u / (η*w.A)^p := by
  rw [powerSum_zoom, div_div, Real.mul_rpow hη w.pos.le, mul_comm (w.A^p)]

/-- The extension to the zero cutoff is the nonnegativity of actual
income; no limiting argument or division by a positive η is needed. -/
private theorem all_income {Z : ℝ} (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 ≤ η)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (j : Fin d) (x : Cell d m) :
    let Y := Z/η^p
    η*(Y*disc p Y)*(frac (line E j x))^2 - (1-disc p Y)*depth E v j x -
      ((1-disc p Y)/gamma p)*gridT2 p E v j x ≤ income p Z E v j x := by
  rcases hη.eq_or_lt with h | h
  · subst η
    simpa [Real.zero_rpow (zero_lt_one.trans hp).ne', disc] using
      income_nonneg hp hZ E v j x
  · exact income_bound hp hZ h E v j x

/-- Reuse the fixed positive-scale identity on the branch where the
scale exists. Its pure first term is obtained by choosing an auxiliary
zero mixture weight, even when the requested cutoff itself is zero. -/
private theorem point_base (w : Plan) {c u : Pt d} (hp : 1 < p)
    (hZ : 0 < powerSum p c u) (hη : 0 ≤ η) (j : Fin d) :
    let z := (powerSum p c u)^(1/p)
    let Y := powerSum p (zoom p c w.A) u / η^p
    let r := coeff p c u j
    qPart p c u j * D₀ w η p z =
      (1-w.α)*(r*z) + w.α*w.A*r*(η*(Y*disc p Y)) := by
  intro z Y r
  rcases hη.eq_or_lt with h | h
  · subst η
    let s : Narrow.Split := ⟨0, 1, w.A, ⟨le_rfl, zero_le_one⟩, zero_lt_one, w.pos⟩
    have he := (Narrow.transfer_point s hp hZ j).2.2.1
    simp only [s, Narrow.D₀, zero_mul, add_zero, sub_zero, one_mul] at he
    rw [D₀, ite_eq_left rfl, add_zero, zero_mul, mul_zero, add_zero,
      mul_left_comm (qPart p c u j)]
    exact congrArg ((1-w.α) * ·) he
  · let s : Narrow.Split := ⟨w.α, η, w.A, w.ratio, h, w.pos⟩
    let b := zoom p c (η*w.A)
    have hY : powerSum p b u = Y := by
      unfold Y b
      rw [powerSum_zoom, scaled_power w p c u h.le]
    have hpos : 0 < powerSum p b u := by
      unfold b
      rw [powerSum_zoom]
      exact div_pos hZ (Real.rpow_pos_of_pos (mul_pos h w.pos) p)
    have hq : qPart p b u j = r * (Y*disc p Y) := by
      have hr : coeff p b u j = r := coeff_zoom p c (mul_pos h w.pos) u j
      rw [← hr, ← hY, ← mul_assoc, coeff, div_mul_cancel₀ _ hpos.ne']
      rfl
    have hd : D₀ w η p z = Narrow.D₀ s p z := by rw [D₀, ite_eq_right h.ne']; rfl
    rw [hd, (Narrow.transfer_point s hp hZ j).2.2.1]
    change (1-w.α)*r*z + w.α*(η*w.A)*qPart p b u j = _
    rw [hq]
    ring

private theorem point_rates (w : Plan) {c u : Pt d} (hp : 1 < p)
    (hZ : 0 < powerSum p c u) (hη : 0 ≤ η) (j : Fin d) :
    let z := (powerSum p c u)^(1/p)
    let Y := powerSum p (zoom p c w.A) u / η^p
    let r := coeff p c u j
    qPart p c u j * H₂ w η p z = w.α*w.A*r*((1-disc p Y)/gamma p) ∧
    qPart p c u j * S w η p z = r*(w.α*w.A*disc p Y-disc p (powerSum p c u)) := by
  intro z Y r
  have hz : z^p = powerSum p c u := by
    unfold z
    rw [one_div, Real.rpow_inv_rpow hZ.le (zero_lt_one.trans hp).ne']
  have hd : 0 < disc p (powerSum p c u) :=
    Real.rpow_pos_of_pos (add_pos zero_lt_one hZ) _
  have hg := gamma_pos hp
  have hq : qPart p c u j = r*(powerSum p c u * disc p (powerSum p c u)) := by
    rw [← mul_assoc, show r * powerSum p c u = c j * |u j|^p from div_mul_cancel₀ _ hZ.ne']
    rfl
  have hr : midShortR p z = disc p (powerSum p c u) := by rw [midShortR, hz]; rfl
  have hr' : R₂ w η p z = disc p Y := by
    unfold Y
    rw [R₂, hz, scaled_power w p c u hη]
    rfl
  have hQ : midShortQ p z = powerSum p c u * disc p (powerSum p c u) := by
    rw [midShortQ, hz, hr]
  rw [hq, H₂, S, hr', hQ, hr, show midShortGamma p = gamma p by rfl]
  constructor <;> field_simp

theorem charge_point (w : Plan) {η : ℝ} {c u : Pt d} (hp : 1 < p) (hc : 0 ≤ c)
    (hZ : 0 < powerSum p c u) (hη : 0 ≤ η) (j : Fin d)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (x : Cell d m) :
    let z := (powerSum p c u)^(1/p)
    let b := zoom p c w.A
    let Q := qPart p c u j
    let V := depth E v j x
    let M := (frac (line E j x))^2
    Q*(D₀ w η p z*M - H₂ w η p z*gridT2 p E v j x + S w η p z*V) ≤
      (1-w.α)*(coeff p c u j*z)*M +
        w.α*w.A*(coeff p c u j*V + coeff p b u j * income p (powerSum p b u) E v j x) -
        coeff p c u j*disc p (powerSum p c u)*V := by
  have hbase := point_base w hp hZ hη j
  obtain ⟨hh,hs⟩ := point_rates w hp hZ hη j
  have hinc := all_income hp (powerSum_nonneg p (zoom_nonneg p hc w.pos) u) hη E v j x
  have hm := mul_le_mul_of_nonneg_left hinc
    (mul_nonneg (mul_nonneg w.ratio.1 w.pos.le) (coeff_bounds p hc u j).1)
  dsimp only at hbase hh hs hm ⊢
  rw [mul_add, mul_sub, ← mul_assoc _ (D₀ _ _ _ _) _, ← mul_assoc _ (H₂ _ _ _ _) _,
    ← mul_assoc _ (S _ _ _ _) _, hbase, hh, hs, coeff_zoom p c w.pos]
  linarith only [hm]

end JointEntropy.Grid.Adaptive

