import JointEntropy.HexEvalDefs

/-! Six-small: restore the exact height after checking both endpoints
of the interval for g. For fixed D and S the *whole* bill, including
the product (1+g)D, is affine in g. -/
open Set
namespace JointEntropy.Hex.Eval

def Cleared (g D S : ℝ) : Prop :=
  ∀ (s : Scene) {k n m : ℝ}, 2 ≤ k → n ∈ Icc (0:ℝ) 9 → n ≤ k-1 →
    GoodSlope s.positive m → trueRaw s g D S k n m ≤ -tax s.positive

private theorem raw_convex (s : Scene) (d a k n m : ℝ) :
    ConvexOn ℝ univ (fun x => trueRaw s x d a k n m) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v _ _ huv
  simp only [smul_eq_mul, trueRaw, raw]
  apply le_of_eq
  linear_combination -(2+0.157+F*sixW k-a+charge s.positive n m s.u s.y s.t -
    d*s.b*sixK k*Real.exp s.ξ)*huv

theorem height {p z l r d a : ℝ} (hl : 0 ≤ l) (hg : g p z ∈ Icc l r)
    (hd : d ≤ D p z) (ha : a ≤ S p z / H₁ p z)
    (h : Cleared l d a) (h' : Cleared r d a) :
    Cleared (g p z) (D p z) (S p z / H₁ p z) := by
  intro s k n m hk hn hnk hm
  refine le_trans ?_ (((raw_convex s d a k n m).le_max_of_mem_Icc
    (mem_univ l) (mem_univ r) hg).trans (max_le (h s hk hn hnk hm) (h' s hk hn hnk hm)))
  have hK : 0 ≤ sixK k := mul_nonneg (by linarith only [hk]) (Real.exp_pos _).le
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (add_nonneg zero_le_one (hl.trans hg.1)))
      s.hb.1.le) hK) (Real.exp_pos s.ξ).le
  dsimp only [trueRaw, raw]
  linarith only [ha,hD]

/-- The canceled income is a constant plus a positive multiple of the
reciprocal power gap; there is no singular denominator for z > 0. -/
theorem income {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    S p z / H₁ p z = 0.65*11.70*(1-1/p) +
      (0.65*11.70-1)*(1-1/p)/((1+z^p)^(1-1/p)-1) := by
  have hp0 := zero_lt_one.trans hp
  have hγ : 0 < 1-1/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hZ := Real.rpow_pos_of_pos hz p
  have hgap := sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right (1:ℝ) hZ) hγ)
  have he : (z^p)^(1-1/p) = z^p/z := by
    rw [← Real.rpow_mul hz.le, mul_sub, mul_one,
      mul_one_div_cancel hp0.ne', Real.rpow_sub_one hz.ne']
  rw [S, H₁, sixH, X, show 1+1/z^p = (1+z^p)/z^p by field_simp; ring,
    Real.div_rpow (by positivity) hZ.le, he]
  have alg (b t u : ℝ) (hb : 0 < b) (hu : 0 < u-1) :
      (0.65*11.70*(u/(b/z))/z-1/b)/((u-1)/(t*b)) =
        0.65*11.70*t + (0.65*11.70-1)*t/(u-1) := by
    rw [div_div_eq_mul_div]
    field_simp
    ring
  exact alg _ _ _ hZ hgap

end JointEntropy.Hex.Eval
