import JointEntropy.StableConvergence

/-! Realize the p-weights at every point by expectations of q-weights.
A common, strictly positive factor suffices. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller.Mix
variable {n N : ℕ} {p q : ℝ} {a : Table n}

theorem draw_pos (ha : Positive a) (p q : ℝ) [NeZero N] (ω : Draw n N) :
    Positive (drawTable p q a ω) := by
  intro i j
  exact mul_pos (Real.rpow_pos_of_pos (ha i j) _)
    (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)) _)
      (Finset.sum_pos (fun k _ => zero_lt_one.trans_le (le_max_right _ _)) Finset.univ_nonempty))

theorem costFactor_pos (hp : 1 < p) (hpq : p < q) : 0 < costFactor (1/q) (p/q) := by
  have hq := (zero_lt_one.trans hp).trans hpq
  have ha := one_div_pos.mpr hq
  have hθ := (div_lt_div_iff_of_pos_right hq).mpr hp
  have ht := (div_lt_one hq).mpr hpq
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (factor_pos (ha.trans hθ) ht) _)
    (moment_pos ha hθ)) (moment_pos ha (hθ.trans ht))

theorem draw_average (ha : Positive a) (hp : 1 < p) (hpq : p < q) (i : Fin n) :
    (∀ (N : ℕ) (x : Point n), Integrable (fun ω : Draw n N => weight (drawTable p q a ω) q i x)
      (law (p/q) n N)) ∧
    (∀ x : Point n, Tendsto (fun N : ℕ => ∫ ω : Draw n N, weight (drawTable p q a ω) q i x
      ∂law (p/q) n N) atTop (𝓝 (costFactor (1/q) (p/q)*weight a p i x))) := by
  let v (x : Point n) : Point n := fun j => (a i j)^(q/p) * |x j|^q
  have hv (x : Point n) : 0 ≤ v x := fun j =>
    mul_nonneg (Real.rpow_nonneg (ha i j).le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hq := (zero_lt_one.trans hp).trans hpq
  have h (x : Point n) := total_moment (one_div_pos.mpr hq)
    ((div_lt_div_iff_of_pos_right hq).mpr hp) ((div_lt_one hq).mpr hpq) (hv x)
  have he (N : ℕ) (ω : Draw n N) (x : Point n) :
      weight (drawTable p q a ω) q i x = (total (p/q) (v x) ω)^(1/q) := by
    simp only [weight, drawTable, v, total, mul_right_comm]
  have hpow (x : Point n) : (power (p/q) (v x))^(1/q/(p/q)) = weight a p i x := by
    have hp0 := zero_lt_one.trans hp
    rw [show 1/q/(p/q) = 1/p by field_simp, weight, power]
    refine congrArg (fun z : ℝ => z^(1/p)) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [v]
    rw [Real.mul_rpow (Real.rpow_nonneg (ha i j).le _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (ha i j).le, ← Real.rpow_mul (abs_nonneg _),
      show q/p*(p/q) = 1 by field_simp, Real.rpow_one, mul_div_cancel₀ _ hq.ne']
  simp_rw [he, ← hpow]
  exact ⟨fun N x => (h x).1 N, fun x => (h x).2⟩

end Teichmuller.Mix
