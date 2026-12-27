import JointEntropy.SixEnvelope
import JointEntropy.NegativePrice

/-! Global secant bounds for the actual splice in six-normal §2.
Beyond sixA the slope is the clipped dual slope at max t sixT₁.
This avoids differentiating a minimum at either transition. -/
open Set
namespace JointEntropy.Hex

variable {t u : ℝ}

theorem slope_mono : Monotone sixNegativeSlope := by
  intro t u h
  rw [← (sixNegative_deriv t).deriv, ← (sixNegative_deriv u).deriv]
  exact sixNegative_convex.monotoneOn_deriv (fun x _ => (sixNegative_deriv x).differentiableAt)
    (mem_univ _) (mem_univ _) h

private theorem envelope_growth (h : t ≤ u) :
    1+sixEnvelopeSlope u ≤ Real.exp ((u-t)/4)*(1+sixEnvelopeSlope t) := by
  have he : 1 ≤ Real.exp ((u-t)/4) :=
    Real.one_le_exp (div_nonneg (sub_nonneg.mpr h) (by norm_num))
  have hk : min (u/4) ((u+Real.log 2)/5) ≤ (u-t)/4 + min (t/4) ((t+Real.log 2)/5) := by
    rw [← min_add_add_left]
    exact le_min ((min_le_left _ _).trans (by linarith only))
      ((min_le_right _ _).trans (by linarith only [h]))
  have he' := Real.exp_le_exp.mpr hk
  rw [Real.exp_add] at he'
  simp only [sixEnvelopeSlope, ← min_add_add_left, ← max_add_add_left, add_zero,
    add_sub_cancel, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one]
  exact min_le_min (le_mul_of_one_le_left (by norm_num) he) (max_le_max he he')

private theorem final_branch (ht : sixA ≤ t) :
    sixNegativeSlope t = sixEnvelopeSlope (max t sixT₁) := by
  have h1 := sixA_bounds.1.trans_le ht
  rw [sixNegativeSlope, ite_eq_right (zero_lt_one.trans h1).not_ge, ite_eq_right h1.not_ge]
  rcases ht.eq_or_lt with rfl | ht
  · rw [ite_eq_left le_rfl, sixSlope_join, max_eq_right sixT₁_bounds.1.le, sixEnvelopeSlope_join]
  rw [ite_eq_right ht.not_ge]
  rcases le_or_gt t sixT₁ with h | h
  · rw [ite_eq_left h, max_eq_right h, sixEnvelopeSlope_join]
  rw [ite_eq_right h.not_ge, max_eq_left h.le]

private theorem growth_from_join (ht : sixA ≤ t) (h : t ≤ u) :
    1+sixNegativeSlope u ≤ Real.exp ((u-t)/4)*(1+sixNegativeSlope t) := by
  have hm := max_sub_max_le_max u sixT₁ t sixT₁
  rw [sub_self, max_eq_left (sub_nonneg.mpr h)] at hm
  rw [final_branch ht, final_branch (ht.trans h)]
  exact (envelope_growth (max_le_max h (le_refl sixT₁))).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hm (by norm_num)))
      (add_nonneg zero_le_one (sixEnvelopeSlope_mem _).1))

theorem slope_growth (ht : 1.5 ≤ t) (h : t ≤ u) :
    1+sixNegativeSlope u ≤ Real.exp ((u-t)/4)*(1+sixNegativeSlope t) :=
  growth_from_join (by linarith only [ht, sixA_bounds.2]) h

private theorem upper_final (ht : sixA ≤ t) (h : t ≤ u) :
    sixNegativeSlope u - sixNegativeSlope t ≤ 0.52*(u-t) := by
  have he := growth_from_join ht h
  have he' : Real.exp (-((u-t)/4)) * (1+sixNegativeSlope u) ≤ 1+sixNegativeSlope t := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact he
  have hpos := add_nonneg zero_le_one (sixNegativeSlope_mem u).1
  have hh := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((u-t)/4))) hpos).trans he'
  linarith only [hh, mul_le_mul_of_nonneg_right (sixNegativeSlope_mem u).2
    (sub_nonneg.mpr h), h]

private theorem middle_formula (ht : t ∈ Icc (1:ℝ) sixA) :
    sixNegativeSlope t = 0.29+sixK₁*(t-1) := by
  rw [sixNegativeSlope, ite_eq_right (zero_lt_one.trans_le ht.1).not_ge]
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, ite_eq_left le_rfl]; norm_num
  rw [ite_eq_right h.not_ge, ite_eq_left ht.2]

private theorem upper_middle (ht : 1 ≤ t) (h : t ≤ u) :
    sixNegativeSlope u - sixNegativeSlope t ≤ 0.52*(u-t) := by
  have aux {v : ℝ} (hv : t ≤ v) (hv' : v ≤ sixA) :
      sixNegativeSlope v - sixNegativeSlope t ≤ 0.52*(v-t) := by
    rw [middle_formula ⟨ht.trans hv, hv'⟩, middle_formula ⟨ht,hv.trans hv'⟩]
    linarith only [mul_le_mul_of_nonneg_right sixK_bounds.2.le (sub_nonneg.mpr hv)]
  rcases le_total sixA t with ht' | ht'
  · exact upper_final ht' h
  rcases le_total u sixA with hu | hu
  · exact aux h hu
  linarith only [aux ht' le_rfl, upper_final le_rfl hu]

private theorem first_formula (ht : t ∈ Icc (0:ℝ) 1) :
    sixNegativeSlope t = 0.35*t^2-0.06*t^3 := by
  rw [sixNegativeSlope, ite_eq_left ht.2]
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  rw [ite_eq_right h.not_ge]

private theorem upper_nonneg (ht : 0 ≤ t) (h : t ≤ u) :
    sixNegativeSlope u - sixNegativeSlope t ≤ 0.52*(u-t) := by
  have aux {v : ℝ} (hv : t ≤ v) (hv' : v ≤ 1) :
      sixNegativeSlope v - sixNegativeSlope t ≤ 0.52*(v-t) := by
    rw [first_formula ⟨ht.trans hv, hv'⟩, first_formula ⟨ht,hv.trans hv'⟩]
    refine (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      (f := fun x => 0.35*x^2-0.06*x^3) (by fun_prop) ?_ ?_
      t ⟨ht,hv.trans hv'⟩ v ⟨ht.trans hv,hv'⟩ hv
    · exact fun x _ => (sixB0_slope_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(sixB0_slope_deriv x).deriv]
      exact (sixB0_curvature (interior_subset hx)).2
  rcases le_total 1 t with ht' | ht'
  · exact upper_middle ht' h
  rcases le_total u 1 with hu | hu
  · exact aux h hu
  linarith only [aux ht' le_rfl, upper_middle le_rfl hu]

theorem slope_upper (h : t ≤ u) :
    sixNegativeSlope u - sixNegativeSlope t ≤ 0.52*(u-t) := by
  rcases le_total 0 t with ht | ht
  · exact upper_nonneg ht h
  rcases le_total 0 u with hu | hu
  · have he := upper_nonneg le_rfl hu
    rw [show sixNegativeSlope 0 = 0 from ite_eq_left le_rfl] at he
    linarith only [he, ht, (sixNegativeSlope_mem t).1]
  rw [sixNegativeSlope, ite_eq_left hu, sixNegativeSlope, ite_eq_left ht]
  linarith only [h]

theorem slope_continuous : Continuous sixNegativeSlope := by
  let C : NNReal := ⟨0.52, by norm_num⟩
  have hd {x y : ℝ} (h : x ≤ y) :
      dist (sixNegativeSlope y) (sixNegativeSlope x) ≤ (C:ℝ)*dist y x := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (slope_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact slope_upper h
  apply LipschitzWith.continuous (K := C)
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  rcases le_total y x with h|h
  · exact hd h
  · rw [dist_comm, dist_comm x y]
    exact hd h

/-- Compare the derivative with the clipped quadratic slope. The old
dual exponential lemma then works at every t, including the origin. -/
theorem negative_exp (t : ℝ) :
    sixNegative t ≤ 1.0472*(t-1+Real.exp (-t)) := by
  let q : ℝ := 1.04715
  let l : ℝ := 1/0.52
  have hq : 0 ≤ q := by unfold q; norm_num
  have hl : 0 < l := by unfold l; norm_num
  have hcap (x : ℝ) : sixNegativeSlope x ≤ negativeSlope q 0 l x := by
    refine le_min (sixNegativeSlope_mem x).2 ?_
    rcases le_total x 0 with hx | hx
    · rw [sixNegativeSlope, ite_eq_left hx]
      exact le_max_right _ _
    apply le_trans _ (le_max_left _ _)
    have he := slope_upper hx
    rw [show sixNegativeSlope 0 = 0 from ite_eq_left le_rfl] at he
    unfold l
    linarith only [he]
  have hm : Monotone (fun x => negativePrice q 0 l x - sixNegative x) := by
    have hd (x : ℝ) := (negativePrice_hasDerivAt hq hl 0 x).fun_sub (sixNegative_deriv x)
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    exact sub_nonneg.mpr (hcap x)
  apply le_trans _ (negativePrice_exp_bound (q := q) (l := l) (t₀ := 0)
    (by unfold q; norm_num) le_rfl (by norm_num) (by unfold l; norm_num) t)
  rcases le_total t 0 with ht | ht
  · rw [sixNegative_of_nonpos ht, negativePrice_eq_zero hq hl ht]
  have he := hm ht
  dsimp only at he
  rw [sixNegative_of_nonpos le_rfl, negativePrice_eq_zero hq hl le_rfl] at he
  exact sub_nonneg.mp (by simpa only [sub_zero] using he)

end JointEntropy.Hex
