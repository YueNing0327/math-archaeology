import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div

/-!
# Order obstruction for the polar contact argument

Use the displacement Δ itself as a second indeterminate.  Dividing by
its lowest surviving power takes care of any factors which vanish on
the comparison curve.  No smoothness, or even continuity, of Δ is used.
-/

open Filter Topology Polynomial

namespace Fawzi.A

/-- The upper contact estimate kills every strictly smaller power of the parameter. -/
theorem displacement_div_pow_tendsto_zero {D n : ℕ} {Δ : ℝ → ℝ} {C : ℝ}
    (hΔ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |Δ t| ≤ C * |t| ^ D) (hn : n < D) :
    Tendsto (fun t => Δ t / t ^ n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hbound : Tendsto (fun t => C * |t| ^ (D - n)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hn)] using
      (tendsto_const_nhds (x := C)).mul (ht.abs.pow (D - n))
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hbound
  filter_upwards [eventually_mem_nhdsWithin, hΔ] with t ht' hb
  have ht0 : t ≠ 0 := ht'
  simp only [Function.comp_apply, abs_div, abs_pow]
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr ht0) n), mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]
  exact hb

/-- At a nonzero polynomial's order of vanishing the normalized limit is nonzero. -/
theorem poly_div_pow_limit {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun t => p.eval t / t ^ p.natTrailingDegree)
      (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
  let q := p /ₘ (X - Polynomial.C 0) ^ p.rootMultiplicity 0
  have hfac : X ^ p.natTrailingDegree * q = p := by
    simpa [q, rootMultiplicity_eq_natTrailingDegree'] using
      pow_mul_divByMonic_rootMultiplicity_eq p 0
  refine ⟨q.eval 0, eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hp, ?_⟩
  have hq : Tendsto (fun t => q.eval t) (𝓝[≠] (0 : ℝ)) (𝓝 (q.eval 0)) :=
    q.continuousWithinAt
  apply hq.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have he := congrArg (Polynomial.eval t) hfac
  simp only [eval_mul, eval_pow, eval_X] at he
  rw [← he, mul_div_cancel_left₀ _ (pow_ne_zero _ ht0)]

/-- A nontrivial relation in the displacement with polynomial coefficients
of degree at most 2d forces contact order at most 2d. -/
theorem order_le_of_relation {d D : ℕ} {c : ℕ → Polynomial ℝ} {Δ : ℝ → ℝ} {C : ℝ}
    (hdeg : ∀ j ≤ d, (c j).natDegree ≤ 2 * d) (hne : ∃ j ≤ d, c j ≠ 0)
    (hΔ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Δ t ≠ 0 ∧ |Δ t| ≤ C * |t| ^ D)
    (hrel : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∑ j ∈ Finset.range (d + 1), (c j).eval t * Δ t ^ j = 0) :
    D ≤ 2 * d := by
  classical
  by_contra! hD
  let k := Nat.find hne
  have hk : k ≤ d ∧ c k ≠ 0 := Nat.find_spec hne
  let n := (c k).natTrailingDegree
  have hn : n < D := lt_of_le_of_lt
    ((natTrailingDegree_le_natDegree (c k)).trans (hdeg k hk.1)) hD
  obtain ⟨L, hL, hlim⟩ := poly_div_pow_limit hk.2
  have hsmall := hΔ.mono fun _ h => h.2
  have hratio := displacement_div_pow_tendsto_zero hsmall hn
  have hzero : Tendsto Δ (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using displacement_div_pow_tendsto_zero (n := 0) hsmall (by omega)
  let f (j : ℕ) (t : ℝ) := (c j).eval t * Δ t ^ j / Δ t ^ k / t ^ n
  have hterm : ∀ j ∈ Finset.range (d + 1),
      Tendsto (f j) (𝓝[≠] (0 : ℝ)) (𝓝 (if j = k then L else (0 : ℝ))) := by
    intro j hj
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hc : c j = 0 := by
        by_contra h
        exact Nat.find_min hne hjk ⟨by simpa using hj, h⟩
      simp [hjk.ne, f, hc]
    · rw [ite_eq_left rfl]
      apply hlim.congr'
      filter_upwards [hΔ] with t ht
      dsimp only [f, n]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ ht.1)]
    · rw [ite_eq_right hkj.ne']
      let b := j - (k + 1)
      have hc : Tendsto (fun t => (c j).eval t) (𝓝[≠] (0 : ℝ)) (𝓝 ((c j).eval 0)) :=
        (c j).continuousWithinAt
      have hm := (hc.mul (hzero.pow b)).mul hratio
      rw [mul_zero] at hm
      apply hm.congr'
      filter_upwards [hΔ] with t ht
      have hpow : Δ t ^ j = Δ t ^ b * Δ t * Δ t ^ k := by
        rw [← pow_succ, ← pow_add, show b + 1 + k = j by unfold b; omega]
      dsimp only [f]
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.1),
        ← mul_assoc, ← mul_div_assoc]
  have hsum := tendsto_finsetSum (f := f) (a := fun j => if j = k then L else (0 : ℝ))
    (Finset.range (d + 1)) hterm
  have hk' : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk.1)
  simp only [Finset.sum_ite_eq', ite_eq_left hk'] at hsum
  apply hL
  refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr' ?_)
  filter_upwards [hrel] with t ht
  simp only [f, div_eq_mul_inv, ← Finset.sum_mul, ht, zero_mul]

end Fawzi.A

