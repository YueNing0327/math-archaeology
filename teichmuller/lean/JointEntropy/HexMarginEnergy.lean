import JointEntropy.HexSmallDefs

/-! Undo the division by v in six-small.md §3 (4). The credit for the
original transverse defect applies to all m+v added labels; it is not
separately subtracted at the removed labels. -/
open Set
namespace JointEntropy.Hex

variable {p z b l u y ξ r v m G : ℝ}

private theorem scale_terms {k : ℝ} (hr : 0 < r) (hk : v*k = r)
    (hξ : ξ = -Real.log r+2*Real.log 2*(v/r)) :
    v*sixK k*Real.exp ξ = 1 ∧ v*sixW k = (r-v)*prefixGap r v := by
  have hk' : k ≠ 0 := right_ne_zero_of_mul (hk.trans_ne hr.ne')
  have he : 1/k = v/r := by
    rw [div_eq_div_iff hk' hr.ne', one_mul, hk]
  constructor
  · rw [sixK, ← mul_assoc, hk, mul_assoc, ← Real.exp_add,
      show -2*Real.log 2/k + ξ = -Real.log r by rw [hξ, ← he]; ring,
      Real.exp_neg, Real.exp_log hr, mul_inv_cancel₀ hr.ne']
  · rw [sixW, ← mul_assoc, mul_sub, hk, mul_one, prefixGap, ← he]
    ring

theorem margin_energy (hl : l ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc 0 (Real.log 2))
    (hy : 0 ≤ y) (hy' : y ≤ -Real.log l) (hG : 0 ≤ G) (hd : l*u ≤ G + 0.157*b)
    (hg : 0 ≤ g p z) (he : Energy p z b) (hb : b ∈ Ioc (0:ℝ) 1) (hv0 : 0 < v)
    (hm0 : 0 ≤ m) (hm : m ≤ r-v) (hmv : m ≤ 9*v) (hvl : v ≤ r/2)
    (hξ : ξ = -Real.log r + 2*Real.log 2*(v/r)) :
    let R := -Real.log l+u-ξ
    let T := shift y u
    v*(2+0.157+u-R+sixP sixNegative (-R)+(1+0.157+u)*1.0472) +
      m*(sixD u y T+sixP sixNegative (-R)-sixP sixNegative (T-R)) -
      (m+v)*(g p z*(G/b)) ≤ allow p z b ξ r v := by
  intro R T
  let n := m/v
  let k := r/v
  let Q := max 0 (l*u/b-0.157)
  let B := sixD u y T+sixP sixNegative (-R)-sixP sixNegative (T-R)
  let A := 2+0.157+u-R+sixP sixNegative (-R)+(1+0.157+u)*1.0472
  have hr : 0 < r := by linarith only [hv0,hvl]
  have hn : n ∈ Icc (0:ℝ) 9 := ⟨div_nonneg hm0 hv0.le, (div_le_iff₀ hv0).mpr hmv⟩
  have hnm : v*n = m := mul_div_cancel₀ _ hv0.ne'
  have hkr : v*k = r := mul_div_cancel₀ _ hv0.ne'
  have hk : 2 ≤ k := (le_div_iff₀ hv0).mpr (by linarith only [hvl])
  have hnk : n ≤ k-1 := by
    apply le_of_mul_le_mul_left _ hv0
    rw [hnm,mul_sub,hkr,mul_one]
    exact hm
  have hQ : Q ≤ G/b := by
    refine max_le (div_nonneg hG hb.1.le) ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb.1, add_mul, div_mul_cancel₀ _ hb.1.ne']
    exact hd
  obtain ⟨hK,hW⟩ := scale_terms hr hkr hξ
  have hE := mul_nonpos_of_nonneg_of_nonpos hv0.le (he hn hnk hu hy hl hy' hk ξ)
  have hlin : v*sixEnergy sixNegative n u R T ξ k y (g p z)
      (S p z/H₁ p z) (D p z/H₁ p z) b (Cb b) Q =
      v*A+m*B-(m+v)*(g p z*Q)-allow p z b ξ r v := by
    unfold sixEnergy allow A B
    linear_combination
      (sixD u y T+sixP sixNegative (-R)-sixP sixNegative (T-R)-g p z*Q) * hnm
      + 2.0472 * hW + g p z*(1+ξ+positivePrice 2.0472 ξ) * hkr
      - (g p z+D p z/H₁ p z*b) * hK
  change v*A+m*B-(m+v)*(g p z*(G/b)) ≤ _
  refine le_trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hg) (add_nonneg hm0 hv0.le))) ?_
  exact sub_nonpos.mp (hlin.symm.trans_le hE)

end JointEntropy.Hex
