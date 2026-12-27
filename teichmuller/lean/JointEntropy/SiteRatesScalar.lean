import JointEntropy.SiteDefs

/-! The unaveraged tangential rate in rank-chain.md §2. The inverse
power representation applies only on the positive half-line. -/
open Set
namespace JointEntropy.Grid.Site

theorem disc_rate_mono {p Z : ℝ} (hp : 1 < p) (hZ : 0 ≤ Z) :
    MonotoneOn (fun u : ℝ => u^(p-1) * disc p (u^p*Z)) (Ici 0) := by
  have hp₀ := zero_lt_one.trans hp
  have he (u : ℝ) (hu : 0 < u) :
      u^(p-1) * disc p (u^p*Z) = (u^(-p) + Z)^(-gamma p) := by
    have hx : u^(-p) + Z = u^(-p) * (1 + u^p*Z) := by
      rw [Real.rpow_neg hu.le, mul_add, mul_one, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hu p).ne', one_mul]
    have hy : -p * -gamma p = p-1 := by
      unfold gamma
      field_simp
    rw [hx, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu.le, hy, disc]
  intro u hu v hv huv
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  dsimp only
  rcases hu.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul, disc]
    positivity
  have hv₀ := h.trans_le huv
  rw [he u h, he v hv₀]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Real.rpow_le_rpow_of_nonpos h huv (neg_nonpos.mpr hp₀.le)) _)
    (neg_nonpos.mpr (gamma_pos hp).le)

end JointEntropy.Grid.Site

