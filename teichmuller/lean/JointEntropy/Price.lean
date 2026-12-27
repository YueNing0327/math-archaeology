import JointEntropy.Column
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Explicit prices for joint.md and the admissible range in eight.md.
All decimal constants in the statements are exact rationals.
-/

noncomputable section
namespace JointEntropy
open Set

def rate (d : ℝ) : ℝ := d / (2 * Real.log 2)
def price (b : ℝ) : ℝ := -2 * Real.log b
def keep (d b : ℝ) : ℝ := 1 - rate d * price b
def cap (ρ b : ℝ) : ℝ := min (1 / ρ * (1 - b)) (price b)

/-- The factor 1/ρ may be cleared only for a positive rate. -/
theorem le_cap_iff {ρ b t : ℝ} (hρ : 0 < ρ) :
    t ≤ cap ρ b ↔ ρ * t ≤ 1 - b ∧ t ≤ price b := by
  rw [cap, le_min_iff, one_div, le_inv_mul_iff₀ hρ]

theorem rate_strict_bounds {d : ℝ} (hd : d ∈ Icc (1/6 : ℝ) 0.173) :
    rate d ∈ Ioo (0 : ℝ) (1/8) := by
  have hc : 0 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact ⟨div_pos (by linarith [hd.1]) hc,
    (div_lt_iff₀ hc).mpr (by linarith [Real.log_two_gt_d9, hd.2])⟩

theorem rate_bounds {d : ℝ} (hd : d ∈ Icc (1/6 : ℝ) 0.173) :
    rate d ∈ Icc (0 : ℝ) (1/8) := Ioo_subset_Icc_self (rate_strict_bounds hd)

theorem price_nonneg {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) : 0 ≤ price b :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hb.1 hb.2)

theorem H_eq_price (b : ℝ) : H b = b * price b / 2 := by
  unfold H Real.negMulLog price
  ring

/-- Chord from b = 1/2 to b = 1, before the two relaxations used in (1) and (2). -/
theorem price_chord {b d : ℝ} (hb : b ∈ Icc (1/2 : ℝ) 1) (hd : 0 ≤ d) :
    rate d * price b ≤ 2 * d * (1 - b) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (show (0 : ℝ) < 1/2 by norm_num)) (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
    (show 0 ≤ 2*(1 - b) by linarith [hb.2])
    (show 0 ≤ 2*b - 1 by linarith [hb.1]) (by ring)
  simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at h
  rw [show 2*(1-b)*(1/2) + (2*b-1) = b by ring, one_div, Real.log_inv] at h
  have hc : 0 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [rate, price, div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left h hd]

theorem price_bounds {b d : ℝ} (hb : b ∈ Icc (1/2 : ℝ) 1)
    (hd : d ∈ Icc (1/6 : ℝ) 0.173) :
    rate d * price b ≤ 1 - b ∧ 1 - d ≤ keep d b := by
  have hd0 : 0 ≤ d := by linarith [hd.1]
  have h := price_chord hb hd0
  constructor
  · exact h.trans (mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (by linarith [hd.2]))
  · unfold keep
    linarith only [h, mul_le_mul_of_nonneg_left hb.1 hd0]

/-- joint.md §1 (2), with its original entropy term rather than the logarithmic price. -/
theorem joint_column {b d u g : ℝ} (hb : b ∈ Icc (1/2 : ℝ) 1)
    (hd : d ∈ Icc (1/6 : ℝ) 0.173) (hu : u ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) :
    (1-g)*u*H b + g*(1-u)*rate d*b*price b + keep d b*b*H u ≤ H ((1-b)*g+b*u) := by
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
  have h := column hb' hu hg (rate_bounds hd).1 (price_nonneg hb') le_rfl (price_bounds hb hd).1
  rw [H_eq_price b, keep]
  linarith only [h]

/-- The two reported uniform coefficients at the endpoints of the d range. -/
theorem keep_endpoint_bounds {b : ℝ} (hb : b ∈ Icc (1/2 : ℝ) 1) :
    125/117 ≤ keep (1/6) b / 0.78 ∧ 827/780 ≤ keep 0.173 b / 0.78 := by
  have h : (1/6 : ℝ) ≤ 0.173 := by norm_num
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.78)).mpr
    exact le_trans (by norm_num) (price_bounds hb (left_mem_Icc.mpr h)).2
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.78)).mpr
    exact le_trans (by norm_num) (price_bounds hb (right_mem_Icc.mpr h)).2

end JointEntropy
end
