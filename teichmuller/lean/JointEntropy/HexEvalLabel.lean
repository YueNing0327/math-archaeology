import JointEntropy.HexEvalDefs

/-! The two conjugate estimates in six-small §5. Treat the zero
coefficient separately; exponential tangents apply only to positive
coefficients. The middle branch is convex because K ≤ k. -/
open Set Real
namespace JointEntropy.Hex.Eval

variable {g k K w ν : ℝ}

/-- The bound used for the χ terms, including the zero-coefficient case. -/
theorem exp_bound (hw : 0 ≤ w) (hν : 0 < ν) (χ : ℝ) (hc : 0 < χ) :
    w*Real.log χ-ν*χ ≤ E w ν := by
  rcases hw.eq_or_lt with hw | hw
  · rw [← hw, E, zero_mul, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_pos hν hc).le
  have h := Real.log_le_sub_one_of_pos (div_pos hc (div_pos hw hν))
  rw [Real.log_div hc.ne' (div_pos hw hν).ne'] at h
  have he : w*(χ/(w/ν)) = ν*χ := by field_simp
  unfold E
  linarith only [mul_le_mul_of_nonneg_left h hw.le, he]

private theorem affine_label {j : ℝ} (hν : 0 < g*K) (hw : 0 ≤ j*g*k+w) (ξ : ℝ) :
    j*g*k*(1+ξ-log j)-g*K*exp ξ+w*ξ ≤ label j k K g w := by
  have he := exp_bound hw hν (exp ξ) (exp_pos ξ)
  rw [log_exp, E] at he
  unfold label
  linarith only [he]

private theorem lower_line (hν : 0 < g*K) (hw : -g*k ≤ w) (ξ : ℝ) :
    g*k*(1+ξ)-g*K*exp ξ+w*ξ ≤ label 1 k K g w := by
  have h := affine_label (j := 1) (k := k) (w := w) hν (by linarith only [hw]) ξ
  simpa only [log_one, sub_zero, one_mul] using h

private theorem upper_line (hν : 0 < g*K) (hw : -g*k ≤ w) (hgk : 0 ≤ g*k) (ξ : ℝ) :
    F*g*k*(1+ξ-log F)-g*K*exp ξ+w*ξ ≤ label F k K g w := by
  exact affine_label hν (by unfold F; linarith only [hw,hgk]) ξ

private theorem middle_convex (hg : 0 < g) (hK : K ≤ k) (w : ℝ) :
    ConvexOn ℝ univ (fun x => g*(k-K)*exp x+w*x) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hg.le (sub_nonneg.mpr hK))]

/-- Two affine extremizers control every label, not only the labels on
the asymptotic rays. -/
theorem bill_bound (hg : 0 < g) (hk : 2 ≤ k) (hK : K ∈ Ioc (0:ℝ) k)
    (hw : -g*k ≤ w) (ξ : ℝ) : bill k K g ξ + w*ξ ≤ B k K g w := by
  have hν := mul_pos hg hK.1
  have hgk := mul_nonneg hg.le (by linarith only [hk] : 0 ≤ k)
  have hF : (1:ℝ) < F := by norm_num [F]
  unfold bill B positivePrice
  split
  · rw [add_zero]
    exact (lower_line hν hw ξ).trans (le_max_left _ _)
  rename_i hξ
  split
  · rename_i ht
    have hc := (middle_convex hg hK.2 w).le_max_of_mem_Icc (mem_univ 0) (mem_univ (log F))
      (show ξ ∈ Icc 0 (log F) from ⟨le_of_not_ge hξ, ht⟩)
    refine le_trans (le_trans (le_of_eq ?_) hc) (max_le ?_ ?_)
    · ring
    · refine le_trans (le_of_eq ?_) ((lower_line hν hw 0).trans (le_max_left _ _))
      rw [exp_zero]
      ring
    · refine le_trans (le_of_eq ?_)
        ((upper_line hν hw hgk (log F)).trans (le_max_right _ _))
      rw [exp_log (zero_lt_one.trans hF)]
      ring
  · exact le_trans (le_of_eq (by ring)) ((upper_line hν hw hgk ξ).trans (le_max_right _ _))

end JointEntropy.Hex.Eval
