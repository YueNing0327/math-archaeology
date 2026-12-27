import JointEntropy.OctReservePoly

/-! First-layer tangent budget, eight-normal.md §5 (8). At the geometric
knee the exponential's tangent at zero would lose too much. Use a second
support at -0.05 there. Both lines are global, so no knowledge of the
location of the clipping switches is required. -/
open Set
namespace JointEntropy.Oct

variable {q β ξ s : ℝ}

private theorem exp_line (x : ℝ) :
    0.95122*(1.05+x) ≤ Real.exp x := by
  have he : 0.95122 ≤ Real.exp (-0.05) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rcases le_total (1.05+x) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right he h).trans ?_
  rw [show 1.05+x = x+0.05+1 by ring]
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem log_fifth (hβ : 0 < β) : 2.608-5*β ≤ -Real.log β := by
  have h := mid_log_lower (β := 4/5) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have ht := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 5) hβ)
  rw [Real.log_mul (by norm_num) hβ.ne'] at ht
  linarith only [h, ht, Real.log_two_gt_d9]

private theorem log_third (hβ : 0 < β) : 2.09-3*β ≤ -Real.log β := by
  have h := mid_log_lower (β := 2/3) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  have ht := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 3) hβ)
  rw [Real.log_mul (by norm_num) hβ.ne'] at ht
  linarith only [h, ht, Real.log_two_gt_d9]

/-- Replace the displacement by an upper bound and the logarithm by a
lower bound. The latter occurs on both sides of the inequality. -/
private theorem relax {w r k L : ℝ}
    (hξ : 0 ≤ ξ) (hw : ξ ≤ w) (hL : L ≤ -Real.log β)
    (hr : 0 ≤ r) (hc : (1+w)*r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ r*(-Real.log β+ξ-0.256)+k)
    (hp : (1+w)*(r*(L+w-0.256)+k) ≤ β-1+L) :
    (1+ξ)*s ≤ β-1-Real.log β := by
  have hsw := hs'.trans (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add le_rfl hw) le_rfl) hr) le_rfl)
  refine (mul_le_mul (add_le_add le_rfl hw) hsw hs
    (add_nonneg zero_le_one (hξ.trans hw))).trans ?_
  linarith only [hp, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hL)]

private theorem reserve_affine (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β)))
    (hs : 0 ≤ s)
    (h₁ : s ≤ 0.2309*(-Real.log β+ξ-0.256)+0.0122)
    (h₂ : s ≤ (25/103)*(-Real.log β+ξ-0.256)+0) :
    (1+ξ)*s ≤ β-1-Real.log β := by
  rcases le_total β 0.194 with ha | ha
  · have hw : ξ ≤ 0.6932 := (hξ.2.trans (min_le_left _ _)).trans
      (by linarith only [Real.log_two_lt_d9])
    exact relax hξ.1 hw (log_fifth hβ.1) (by norm_num) (by norm_num) hs h₁
      (by linarith only [ha])
  have hw := hξ.2.trans (min_le_right _ _)
  have hw' : (1/6)*(1-β)/β ≤ 1 := (div_le_one hβ.1).mpr (by linarith only [ha])
  rcases le_total β 0.25 with hb | hb
  · exact relax hξ.1 hw (log_fifth hβ.1) (by norm_num) (by linarith only [hw']) hs h₁
      (reserve_poly_fifth ha hb)
  have hc : (1+(1/6)*(1-β)/β)*(25/103) ≤ 1 := by linarith only [hw']
  rcases le_total β 0.42 with hd | hd
  · exact relax hξ.1 hw (log_third hβ.1) (by norm_num) hc hs h₂
      (reserve_poly_third hb hd)
  · have hL : 2*(1-β)/(1+β) ≤ -Real.log β :=
      (div_le_iff₀ (add_pos zero_lt_one hβ.1)).mpr
        ((mid_log_lower hβ).trans_eq (mul_comm _ _))
    exact relax hξ.1 hw hL (by norm_num) hc hs h₂ (reserve_poly_wide hd hβ.2)

/-- The common delayed exponential majorant for both dimensions in (8).
The bound needs neither the slope cap nor an exact location of the knee. -/
theorem reserve_of_exp (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β))) (hs : 0 ≤ s)
    (he : s ≤ (1-Real.exp (-(0.10/4.12)*max (-Real.log β+ξ-0.256) 0))/0.10) :
    (1+ξ)*s ≤ β-1-Real.log β := by
  rcases le_total (-Real.log β+ξ-0.256) 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, Real.exp_zero, sub_self, zero_div] at he
    rw [le_antisymm he hs, mul_zero]
    exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1)
  rw [max_eq_left hx, le_div_iff₀ (by norm_num : (0:ℝ) < 0.10)] at he
  refine reserve_affine hβ hξ hs ?_ ?_
  · linarith only [he, hx, exp_line (-(0.10/4.12)*(-Real.log β+ξ-0.256))]
  · linarith only [he, Real.add_one_le_exp (-(0.10/4.12)*(-Real.log β+ξ-0.256))]

theorem rate_reserve (hq : admissible q) (hT : 0.258 ≤ T q)
    (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) ((1/6)*(1-β)/β))) :
    (1+ξ)*rate q (-Real.log β+ξ) ≤ β-1-Real.log β := by
  refine reserve_of_exp hβ hξ (rate_mem hq _).1 ((min_le_right _ _).trans ?_)
  refine div_le_div_of_nonneg_right (sub_le_sub le_rfl (Real.exp_le_exp.mpr ?_)) (by norm_num)
  exact mul_le_mul_of_nonpos_left
    (max_le_max (sub_le_sub le_rfl (by linarith only [hT])) le_rfl) (by norm_num)

end JointEntropy.Oct
