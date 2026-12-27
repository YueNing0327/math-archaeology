import JointEntropy.CrossDefs

/-! min-coordinate.md §3, the long-row branch. The three-term
arithmetic/geometric mean is used as a polynomial identity. This avoids
taking a cube root and keeps the degenerate excess e = 0 separate. -/

open Set Real
namespace JointEntropy.Cross

private theorem cubic {τ v : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hv : 0 < v) :
    (1+τ/3)^3 ≤ 1 + τ*v + 1/(2*v) := by
  have h₂ : τ^2 ≤ τ := by
    rw [sq]
    exact mul_le_of_le_one_right hτ.1 hτ.2
  have h₃ : τ^3 ≤ τ := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) hτ.2).trans h₂
  have hlin : (37:ℝ)/27*τ ≤ τ*v + 1/(2*v) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg hτ.1 (sq_nonneg (v-37/54)), hτ.2]
  linarith only [hlin,h₂,h₃]

private theorem three_terms {A r τ : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (h : (1+τ/3)^3 ≤ A*r^2) : 3+τ ≤ A+2*r := by
  by_contra! hn
  have hlt := pow_lt_pow_left₀ hn (by positivity : 0 ≤ A+2*r) (by decide : (3:ℕ) ≠ 0)
  linarith only [hlt,h,mul_nonneg (sq_nonneg (A-r)) (by positivity : 0 ≤ A+8*r)]

theorem long_line {b e s D : ℝ} (hb : 0 < b) (he : 0 ≤ e)
    (hD : D ∈ Icc 0 e) (hs : s = 1+e-D) :
    D ≤ b/2+e*(b/s+2*√((1+e)/b)-3) := by
  rcases he.eq_or_lt with h|he
  · have hd : D = 0 := le_antisymm (hD.2.trans_eq h.symm) hD.1
    rw [hd, ← h, zero_mul, add_zero]
    positivity
  have hs0 : 0 < s := by linarith only [hs,hD.2]
  have hτ : D/e ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hD.1 he.le, (div_le_one he).mpr hD.2⟩
  have h1 : 1+D/e*(e/(1+e)) ≤ (1+e)/s := by
    rw [show D/e*(e/(1+e)) = D/(1+e) by field_simp,
      show (1+e)/s = 1+D/s by rw [← show s+D = 1+e by linarith only [hs], add_div, div_self hs0.ne']]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hD.1 hs0 (by linarith only [hD.1,hs]))
  have hprod : (1+D/e/3)^3 ≤ (b/s+b/(2*e))*(√((1+e)/b))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    apply (cubic hτ (by positivity : 0 < e/(1+e))).trans
    apply (add_le_add h1 le_rfl).trans_eq
    field_simp
  have h := three_terms (by positivity) (Real.sqrt_nonneg _) hprod
  have h' := mul_le_mul_of_nonneg_right h he.le
  rw [add_mul, div_mul_cancel₀ _ he.ne', add_mul, add_mul,
    show b/(2*e)*e = b/2 by field_simp] at h'
  linarith only [h']

/-- Retaining max(1,l) only strengthens the two-term mean estimate. -/
theorem long_point {b l e s : ℝ} (hb : 0 < b) (hl : 0 < l) (he : 0 ≤ e) (_hs : 1 ≤ s) :
    b/s+2*√((1+e)/b)-3 ≤ (1+e)/l+b/s+max 1 l/b-3 := by
  have h : 2*√((1+e)/b) ≤ (1+e)/l+l/b := by
    have hmul : (1+e)/l*(l/b) = (1+e)/b := by field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hmul, sq_nonneg ((1+e)/l-l/b)]
  linarith only [h, div_le_div_of_nonneg_right (le_max_right (1:ℝ) l) hb.le]

end JointEntropy.Cross
