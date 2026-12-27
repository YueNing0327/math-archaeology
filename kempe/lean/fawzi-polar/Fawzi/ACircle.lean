import Fawzi.AExpansion
import Fawzi.AOrder
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A: remove all copies of the circle equation on the actual polar arc. -/

noncomputable section
namespace Fawzi.A
open MvPolynomial Filter Topology

def circle (b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 - (1 + C b * X 1) ^ 2

def circleDen (b t : ℝ) : ℝ := 1 + t ^ 2 - b * (1 - t ^ 2)

def polarArc (t h : ℝ) : Fin 2 → ℝ := ![2*t / h, (1-t^2) / h]

theorem circle_eval_arc (b t h : ℝ) (hh : h ≠ 0) :
    eval (polarArc t h) (circle b) =
      ((1+t^2)^2 - (h + b*(1-t^2))^2) / h^2 := by
  simp [polarArc, circle]
  field_simp
  ring

theorem circle_eval_gap (b t δ : ℝ) (hh : circleDen b t + δ ≠ 0) :
    eval (polarArc t (circleDen b t + δ)) (circle b) =
      -δ * (2*(1+t^2)+δ) / (circleDen b t + δ)^2 := by
  rw [circle_eval_arc _ _ _ hh]
  unfold circleDen
  ring

theorem circle_eval_reference (b t : ℝ) (hh : circleDen b t ≠ 0) :
    eval (polarArc t (circleDen b t)) (circle b) = 0 := by
  simpa using circle_eval_gap b t 0 (by simpa using hh)

theorem circleDen_eventually_pos {b : ℝ} (hb : b < 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < circleDen b t := by
  have hc : Continuous (circleDen b) := by unfold circleDen; fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by simp [circleDen, hb]))

theorem circle_not_isUnit (b : ℝ) : ¬IsUnit (circle b) := by
  intro hu
  have h := hu.map (eval (![1, 0] : Fin 2 → ℝ))
  simp [circle] at h

/-- Only the sign of the displacement matters for removing the factors.
No regularity of the support or of the zero set is assumed. -/
theorem remove_circle_factors {b : ℝ} (hb : b < 1) {h : ℝ → ℝ}
    (hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < h t - circleDen b t)
    {Q : MvPolynomial (Fin 2) ℝ} (hne : Q ≠ 0)
    (hQ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), eval (polarArc t (h t)) Q = 0) :
    ∃ (k : ℕ) (R : MvPolynomial (Fin 2) ℝ), Q = circle b ^ k * R ∧
      R ≠ 0 ∧ ¬ circle b ∣ R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), eval (polarArc t (h t)) R = 0 := by
  have hm := FiniteMultiplicity.of_not_isUnit (circle_not_isUnit b) hne
  obtain ⟨R, he, hn⟩ := hm.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, R, he, right_ne_zero_of_mul (he ▸ hne), hn,
    totalDegree_le_of_dvd_of_isDomain (he.symm ▸ dvd_mul_left R _) hne, ?_⟩
  filter_upwards [hgap, hQ, (circleDen_eventually_pos hb).filter_mono nhdsWithin_le_nhds]
    with t hδ hz hp
  have hh : 0 < h t := hp.trans (sub_pos.mp hδ)
  have hG : eval (polarArc t (h t)) (circle b) ≠ 0 := by
    have h0 := circle_eval_gap b t (h t - circleDen b t) (by simpa using hh.ne')
    rw [add_sub_cancel] at h0
    rw [h0]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hδ.ne') (by positivity))
      (pow_ne_zero 2 hh.ne')
  rw [he, map_mul, map_pow] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hG)

/-- Substitute the second coordinate. -/
def circleLift : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  Polynomial.aeval (X (1 : Fin 2))

theorem eval_circleLift (x : Fin 2 → ℝ) (A : Polynomial ℝ) :
    eval x (circleLift A) = A.eval (x 1) := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [map_add, map_add, ha, hb, Polynomial.eval_add]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [circleLift]

/-- Division with remainder by the monic quadratic in the first variable.
Only a remainder of the form A(q)+p B(q) survives. -/
theorem circle_remainder (b : ℝ) (R : MvPolynomial (Fin 2) ℝ) :
    ∃ (S : MvPolynomial (Fin 2) ℝ) (A B : Polynomial ℝ),
      R = circle b * S + circleLift A + X 0 * circleLift B := by
  induction R using MvPolynomial.induction_on with
  | C r => exact ⟨0, Polynomial.C r, 0, by simp [circleLift]⟩
  | add P Q hp hq =>
    obtain ⟨S, A, B, rfl⟩ := hp
    obtain ⟨S', A', B', rfl⟩ := hq
    refine ⟨S + S', A + A', B + B', ?_⟩
    rw [map_add, map_add]
    ring
  | mul_X P i hp =>
    obtain ⟨S, A, B, rfl⟩ := hp
    fin_cases i
    · refine ⟨S * X 0 + circleLift B,
        ((1 + Polynomial.C b * Polynomial.X)^2 - Polynomial.X^2) * B, A, ?_⟩
      simp [circleLift, circle]
      ring
    · refine ⟨S * X 1, A * Polynomial.X, B * Polynomial.X, ?_⟩
      simp [circleLift]
      ring

private theorem circleDen_pos_lt_one {b t : ℝ} (hb : b < 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < circleDen b t := by
  have he : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
  unfold circleDen
  nlinarith [mul_pos (sub_pos.mpr hb) he]

private theorem reference_y_inj {b : ℝ} (hb : b < 1) :
    Set.InjOn (fun t => (1-t^2) / circleDen b t) (Set.Ioo (0 : ℝ) 1) := by
  intro s hs t ht he
  have h := (div_eq_div_iff (circleDen_pos_lt_one hb hs).ne'
    (circleDen_pos_lt_one hb ht).ne').mp he
  have hsq : s^2 = t^2 := by
    unfold circleDen at h
    linarith
  exact (sq_eq_sq₀ hs.1.le ht.1.le).mp hsq

private theorem vanishing_reference_y {b : ℝ} (hb : b < 1) (P : Polynomial ℝ)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, P.eval ((1-t^2) / circleDen b t) = 0) :
    P = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).image (reference_y_inj hb)).mono
  rintro _ ⟨t, ht, rfl⟩
  simpa using hv t ht

/-- The reference arc is not contained in a second plane curve unless
the latter has the circle as a factor. This uses t and -t, not any
smoothness or an irreducibility assertion about the given polynomial. -/
theorem circle_dvd_of_reference_zero {b : ℝ} (hb : b < 1)
    {R : MvPolynomial (Fin 2) ℝ}
    (hz : ∀ t : ℝ, circleDen b t ≠ 0 → eval (polarArc t (circleDen b t)) R = 0) :
    circle b ∣ R := by
  obtain ⟨S, A, B, he⟩ := circle_remainder b R
  have hab (t : ℝ) (ht : circleDen b t ≠ 0) :
      A.eval ((1-t^2)/circleDen b t) +
      (2*t/circleDen b t) * B.eval ((1-t^2)/circleDen b t) = 0 := by
    have h := hz t ht
    rw [he, map_add, map_add, map_mul, circle_eval_reference b t ht,
      zero_mul, zero_add, map_mul, eval_X, eval_circleLift, eval_circleLift] at h
    exact h
  have hAB (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      A.eval ((1-t^2)/circleDen b t) = 0 ∧ B.eval ((1-t^2)/circleDen b t) = 0 := by
    have hd := (circleDen_pos_lt_one hb ht).ne'
    have hd' : circleDen b (-t) = circleDen b t := by simp [circleDen]
    have hp := hab t hd
    have hm := hab (-t) (hd'.trans_ne hd)
    rw [hd', neg_sq, mul_neg, neg_div, neg_mul] at hm
    refine ⟨by linarith, ?_⟩
    exact (mul_eq_zero.mp (show (2*t/circleDen b t) * B.eval ((1-t^2)/circleDen b t) = 0
      by linarith)).resolve_left (div_ne_zero (mul_ne_zero two_ne_zero ht.1.ne') hd)
  have ha := vanishing_reference_y hb A fun t ht => (hAB t ht).1
  have hB := vanishing_reference_y hb B fun t ht => (hAB t ht).2
  exact ⟨S, by simpa [ha, hB] using he⟩

theorem circle_reference_nonzero {b : ℝ} (hb : b < 1)
    {R : MvPolynomial (Fin 2) ℝ} (hn : ¬ circle b ∣ R) :
    ∃ t : ℝ, circleDen b t ≠ 0 ∧ eval (polarArc t (circleDen b t)) R ≠ 0 := by
  by_contra! h
  exact hn (circle_dvd_of_reference_zero hb h)

/-- The constant-in-displacement coefficient is exactly the polynomial
obtained by clearing denominators on the reference arc. -/
theorem circle_expansion (b : ℝ) (R : MvPolynomial (Fin 2) ℝ) :
    ∃ c : ℕ → Polynomial ℝ,
      (∀ j ≤ R.totalDegree, (c j).natDegree ≤ 2 * R.totalDegree) ∧
      ∀ t δ : ℝ, circleDen b t + δ ≠ 0 →
        (circleDen b t + δ)^R.totalDegree * eval (polarArc t (circleDen b t + δ)) R =
        ∑ j ∈ Finset.range (R.totalDegree+1), (c j).eval t * δ^j := by
  let e : Fin 2 → ℝ := ![1, 0]
  let f : Fin 2 → ℝ := ![0, 1]
  obtain ⟨c, hd, he⟩ := exists_expansion R e f 0 b
  refine ⟨c 0, hd 0 (Nat.zero_le _), ?_⟩
  intro t δ hs
  have h := he t δ 0 hs
  have hp : (fun i => (2*t*e i + (1-t^2)*f i + 0*(0 : Fin 2 → ℝ) i) /
      (1+t^2-b*(1-t^2)+δ)) = polarArc t (circleDen b t + δ) := by
    funext i
    fin_cases i <;> simp [e, f, polarArc, circleDen]
  rw [hp, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))] at h
  · simpa only [circleDen, pow_zero, mul_one] using h
  intro k _ hk
  rw [zero_pow hk, mul_zero]

theorem circle_cleared_reference {b : ℝ} (hb : b < 1)
    {R : MvPolynomial (Fin 2) ℝ} (hn : ¬ circle b ∣ R) :
    ∃ c : ℕ → Polynomial ℝ, c 0 ≠ 0 ∧
      (∀ j ≤ R.totalDegree, (c j).natDegree ≤ 2 * R.totalDegree) ∧
      ∀ t δ : ℝ, circleDen b t + δ ≠ 0 →
        (circleDen b t + δ)^R.totalDegree * eval (polarArc t (circleDen b t + δ)) R =
        ∑ j ∈ Finset.range (R.totalDegree+1), (c j).eval t * δ^j := by
  obtain ⟨c, hd, he⟩ := circle_expansion b R
  refine ⟨c, ?_, hd, he⟩
  obtain ⟨t, ht, ht'⟩ := circle_reference_nonzero hb hn
  have h := he t 0 (by simpa using ht)
  rw [add_zero] at h
  intro hz
  apply mul_ne_zero (pow_ne_zero R.totalDegree ht) ht'
  rw [h]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j 0 with rfl | hne
  · simp [hz]
  · rw [zero_pow hne, mul_zero]

/-- Once circle factors are gone, the coefficient of gap-degree zero is
already nonzero. The elementary order obstruction now applies to R. -/
theorem circle_residual_degree {b K : ℝ} (hb : b < 1) {h : ℝ → ℝ} {D : ℕ}
    (hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 < h t - circleDen b t ∧ h t - circleDen b t ≤ K * |t|^D)
    {R : MvPolynomial (Fin 2) ℝ} (hn : ¬ circle b ∣ R)
    (hR : ∀ᶠ t in 𝓝[≠] (0 : ℝ), eval (polarArc t (h t)) R = 0) :
    D ≤ 2 * R.totalDegree := by
  obtain ⟨c, hnz, hd, he⟩ := circle_cleared_reference hb hn
  apply order_le_of_relation hd ⟨0, Nat.zero_le _, hnz⟩
    (Δ := fun t => h t - circleDen b t) (C := K)
  · exact hgap.mono fun _ h => ⟨h.1.ne', (abs_of_pos h.1).trans_le h.2⟩
  filter_upwards [hgap, hR, (circleDen_eventually_pos hb).filter_mono nhdsWithin_le_nhds]
    with t hδ hz hp
  have hh : 0 < h t := hp.trans (sub_pos.mp hδ.1)
  have he' := he t (h t - circleDen b t) (by simpa using hh.ne')
  rwa [add_sub_cancel, hz, mul_zero, eq_comm] at he'

/-- The plane degree estimate via explicit removal of all circle factors. -/
theorem degree_via_circle {b K : ℝ} (hb : b < 1) {h : ℝ → ℝ} {D : ℕ}
    (hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 < h t - circleDen b t ∧ h t - circleDen b t ≤ K * |t|^D)
    {Q : MvPolynomial (Fin 2) ℝ} (hne : Q ≠ 0)
    (hQ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), eval (polarArc t (h t)) Q = 0) :
    D ≤ 2 * Q.totalDegree := by
  obtain ⟨_, _, _, _, hn, hd, hR⟩ :=
    remove_circle_factors hb (hgap.mono fun _ h => h.1) hne hQ
  exact (circle_residual_degree hb hgap hn hR).trans (Nat.mul_le_mul_left 2 hd)

end Fawzi.A
