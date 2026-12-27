import JointEntropy.MidPrice
import Mathlib.Analysis.Complex.ExponentialBounds

/-! First-layer slope test of unified_mid.md §1, without the 800 mesh cells.
For x = 1 - β, the elementary logarithm bound leaves three polynomials.
The active part of the estimate retains a margin of 0.0055. -/

noncomputable section
namespace JointEntropy
open Set

variable {β ξ m r : ℝ}

/-- A first-order Padé bound, proved on the entire interval (0,1]. -/
theorem mid_log_lower (hβ : β ∈ Ioc (0:ℝ) 1) :
    2*(1-β) ≤ (1+β)*(-Real.log β) := by
  let f := fun x : ℝ => Real.log x + 2*(1-x)/(1+x)
  let g := fun x : ℝ => (x-1)^2 / (x*(1+x)^2)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hp : 0 < 1+x := by positivity
    have h := hasDerivAt_id' x
    have hc := ((h.const_sub 1).const_mul 2).div (h.const_add 1) hp.ne'
    convert (Real.hasDerivAt_log hx.ne').add hc using 1
    unfold g
    field_simp
    ring
  have hf : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ioi (0:ℝ))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      unfold g
      positivity
  have h := hf (mem_Ioi.mpr hβ.1) (mem_Ioi.mpr zero_lt_one) hβ.2
  have hp : 0 < 1+β := by linarith [hβ.1]
  simp only [f, Real.log_one, sub_self, mul_zero, zero_div, add_zero] at h
  rw [mul_comm (1+β), ← div_le_iff₀ hp]
  linarith only [h]

/-- The polynomial remainders are bounded by completing a square in the
first case, and expanding at the left endpoints in the last two. -/
private theorem mid_poly_low {x : ℝ} (hx : 0 ≤ x) :
    0.011 ≤ x^2 - 0.153*(1+0.39*x)*(2*x + (2-x)*(0.39*x-0.21)) := by
  linarith only [sq_nonneg (0.8812567*x - 0.2162043), pow_nonneg hx 3]

private theorem mid_poly_medium {x : ℝ} (hx : 0.55 ≤ x) :
    0.011 ≤ x^2 - 0.153*(1+0.7*x)*(2*x + (2-x)*(0.7*x-0.21)) := by
  linarith only [sub_nonneg.mpr hx, sq_nonneg (x-0.55), pow_nonneg (sub_nonneg.mpr hx) 3]

private theorem mid_poly_high {x : ℝ} (hx : 0.75 ≤ x) :
    0.011 ≤ x^2 - 0.153*(1+0.7)*(2*x + (2-x)*(0.7-0.21)) := by
  linarith only [sub_nonneg.mpr hx, sq_nonneg (x-0.75)]

private theorem mid_envelope (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β))) :
    ∃ w : ℝ, ξ ≤ w ∧ w ≤ 0.7 ∧
      0.011 ≤ (1-β)^2 - 0.153*(1+w)*(2*(1-β) + (1+β)*(w-0.21)) := by
  have hx := sub_nonneg.mpr hβ.2
  have hξ' := hξ.2.trans (min_le_right _ _)
  rcases le_total 0.45 β with h | h
  · refine ⟨0.39*(1-β), hξ'.trans ((div_le_iff₀ hβ.1).mpr ?_), by linarith [hβ.1], ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right h hx, hx]
    · linarith only [mid_poly_low hx]
  rcases le_total 0.25 β with h' | h'
  · refine ⟨0.7*(1-β), hξ'.trans ((div_le_iff₀ hβ.1).mpr ?_), by linarith [hβ.1], ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right h' hx, hx]
    · linarith only [mid_poly_medium (show 0.55 ≤ 1-β by linarith)]
  · refine ⟨0.7, (hξ.2.trans (min_le_left _ _)).trans ?_, le_rfl, ?_⟩
    · linarith only [Real.log_two_lt_d9]
    · linarith only [mid_poly_high (show 0.75 ≤ 1-β by linarith)]

/-- Before truncation at zero. The comparison is monotone in ξ; the logarithm
coefficient 1 - K(1+w) remains positive in all three ranges. -/
theorem mid_first_margin (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β))) :
    (1+ξ)*(0.153*(-Real.log β + ξ - 0.21)) + 0.0055 ≤ β-1-Real.log β := by
  obtain ⟨w, hw, hw', hpoly⟩ := mid_envelope hβ hξ
  have hlog := Real.log_nonpos hβ.1.le hβ.2
  have hmono := mul_nonneg (sub_nonneg.mpr hw)
    (show 0 ≤ 0.79 - Real.log β + w + ξ by linarith [hξ.1])
  have h₁ := mul_le_mul_of_nonneg_left (mid_log_lower hβ)
    (show 0 ≤ 1 - 0.153*(1+w) by linarith)
  have h₂ : (1+w)*(0.153*(-Real.log β+w-0.21)) + 0.0055 ≤ β-1-Real.log β := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+β by linarith [hβ.1])
    linarith only [hpoly, h₁, hβ.2]
  linarith only [h₂, hmono]

/-- This test only needs the linear part of the slope bound, not its cap. -/
theorem mid_first_slope (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β)))
    (hm : m ≤ min 0.377 (0.153 * max (-Real.log β + ξ - 0.21) 0)) :
    (1+ξ)*m ≤ β-1-Real.log β := by
  have h := mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _))
    (show 0 ≤ 1+ξ by linarith [hξ.1])
  rcases le_total (-Real.log β + ξ - 0.21) 0 with hu | hu
  · rw [max_eq_right hu, mul_zero, mul_zero] at h
    exact h.trans (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hβ.1))
  · rw [max_eq_left hu] at h
    linarith only [h, mid_first_margin hβ hξ]

/-- Both one-sided derivatives exist by midB_hasLeftDeriv and midB_hasRightDeriv.
The first-layer payment holds even at a switch of the minimizing branch. -/
theorem mid_first_one_sided (hr : 9 ≤ r) (hβ : β ∈ Ioc (0:ℝ) 1)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β))) :
    let T := -Real.log β + ξ
    (1+ξ)*derivWithin (midB r) (Iio T) T ≤ β-1-Real.log β ∧
    (1+ξ)*derivWithin (midB r) (Ioi T) T ≤ β-1-Real.log β := by
  intro T
  obtain ⟨_, h, h'⟩ := midB_one_sided hr T
  exact ⟨mid_first_slope hβ hξ h', mid_first_slope hβ hξ (h.trans h')⟩

/-- The uncapped zero branch also has the stated reserve on the old mesh
range. It suffices to compare at 0.9, using one rational Taylor bound. -/
private theorem mid_zero_margin (hβ : β ∈ Ioc (0:ℝ) 0.9) :
    0.00536 < β-1-Real.log β := by
  have h₀ : Real.log 0.9 < (-0.10536:ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 0.9), Real.exp_neg,
      lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 6)
      (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := Real.log_le_sub_one_of_pos (div_pos hβ.1 (by norm_num : (0:ℝ) < 0.9))
  rw [Real.log_div hβ.1.ne' (by norm_num), div_eq_mul_inv] at h
  norm_num at h
  linarith only [h₀, h, hβ.2]

theorem mid_first_reserve (hβ : β ∈ Ioc (0:ℝ) 0.9)
    (hξ : ξ ∈ Icc 0 (min (Real.log 2) (0.173*(1-β)/β)))
    (hm : m ≤ min 0.377 (0.153 * max (-Real.log β + ξ - 0.21) 0)) :
    (1+ξ)*m + 0.00536 < β-1-Real.log β := by
  have h := mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _))
    (show 0 ≤ 1+ξ by linarith [hξ.1])
  rcases le_total (-Real.log β + ξ - 0.21) 0 with hu | hu
  · rw [max_eq_right hu, mul_zero, mul_zero] at h
    linarith only [h, mid_zero_margin hβ]
  · rw [max_eq_left hu] at h
    have hβ' : β ∈ Ioc (0:ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
    linarith only [h, mid_first_margin hβ' hξ]

end JointEntropy
end
