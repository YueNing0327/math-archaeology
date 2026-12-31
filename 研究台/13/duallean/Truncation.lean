/-
SPDX-License-Identifier: Apache-2.0
Lower control of the expected log of a sample mean. Truncate only the
numerator of the fluctuation, never the logarithm or the entropy budget.
-/
import StrictJensen

open Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace DualClock

def cut (s : ℝ) (K : ℕ) (x : ℝ) := min (expScore s x) (K:ℝ)
def mu (s : ℝ) (K : ℕ) := ∫ x, cut s K x ∂raw
def fluct (s : ℝ) (K : ℕ) (x : ℝ) := mu s K - cut s K x

theorem cut_nonneg (s : ℝ) (K : ℕ) (x : ℝ) : 0 ≤ cut s K x :=
  le_min (Real.exp_pos _).le (Nat.cast_nonneg K)

theorem cut_measurable (s : ℝ) (K : ℕ) : Measurable (cut s K) := by
  unfold cut expScore
  fun_prop

theorem cut_int (s : ℝ) (K : ℕ) : Integrable (cut s K) raw := by
  refine (integrable_const (K:ℝ)).mono' (cut_measurable s K).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg _ _ _)]
  exact min_le_right _ _

theorem mu_limit {s : ℝ} (hs : s < 1) : Tendsto (mu s) atTop (𝓝 (mg s)) := by
  rw [← mg_formula hs]
  refine tendsto_integral_of_dominated_convergence (F := cut s) (expScore s)
    (fun K => (cut_int _ _).aestronglyMeasurable) (score_int hs)
    (fun K => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg _ _ _)]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
      (eventually_ge_atTop (expScore s x))).mono fun k hk => (min_eq_left hk).symm

theorem fluct_int (s : ℝ) (K : ℕ) : Integrable (fluct s K) raw :=
  (integrable_const _).sub (cut_int _ _)

theorem fluct_sq (s : ℝ) (K : ℕ) : Integrable (fun x => fluct s K x ^ 2) raw := by
  refine (integrable_const ((|mu s K|+K)^2)).mono'
    ((fluct_int s K).aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans
  exact add_le_add le_rfl ((abs_of_nonneg (cut_nonneg _ _ _)).le.trans (min_le_right _ _))

theorem fluct_zero (s : ℝ) (K : ℕ) : (∫ x, fluct s K x ∂raw) = 0 := by
  unfold fluct
  rw [integral_sub (integrable_const _) (cut_int _ _),integral_const,probReal_univ,one_smul]
  exact sub_self _

theorem reciprocal_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    3 - 2*x/a ≤ a^2 * x⁻¹ ^ 2 := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (a-x)) (add_nonneg ha.le
    (mul_nonneg (by norm_num : (0:ℝ)≤2) hx.le))]

variable {n : ℕ} [NeZero n]

theorem inverse_average (s : ℝ) (ω : Sample n) :
    (avg n (expScore s) ω)⁻¹ ^ 2 ≤ avg n (expScore (-2*s)) ω := by
  let a := avg n (expScore s) ω
  have ha : 0 < a := avg_pos (fun _ => Real.exp_pos _) _
  have hn := nat_pos n
  have h (i : Fin n) : 3 - 2*expScore s (ω i)/a ≤ a^2 * expScore (-2*s) (ω i) := by
    have he : (expScore s (ω i))⁻¹ ^ 2 = expScore (-2*s) (ω i) := by
      unfold expScore
      rw [← Real.exp_neg,sq,← Real.exp_add]
      congr 1
      ring
    rw [← he]
    exact reciprocal_tangent ha (Real.exp_pos _)
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    div_eq_mul_inv,← sum_mul] at hs
  have he : (∑ i, expScore s (ω i)) = (n:ℝ) * a := (mul_inv_cancel_left₀ hn.ne' _).symm
  rw [he,← mul_assoc, mul_assoc _ a a⁻¹, mul_inv_cancel₀ ha.ne',mul_one] at hs
  change a⁻¹ ^ 2 ≤ (n:ℝ)⁻¹ * ∑ i, expScore (-2*s) (ω i)
  field_simp
  simp only [neg_mul] at hs ⊢
  linarith only [hs]

theorem point_lower (s : ℝ) {K : ℕ} (hμ : 0 < mu s K) {δ : ℝ} (hδ : 0 < δ)
    (ω : Sample n) :
    Real.log (mu s K) ≤ Real.log (avg n (expScore s) ω) +
      (4*δ)⁻¹ * (avg n (fluct s K) ω)^2 + δ * avg n (expScore (-2*s)) ω := by
  let a := avg n (expScore s) ω
  let b := avg n (fluct s K) ω
  have ha : 0 < a := avg_pos (fun _ => Real.exp_pos _) _
  have hfl : mu s K - a ≤ b := by
    have he : b = mu s K - avg n (cut s K) ω := by
      simp only [b,avg,fluct,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_sub,inv_mul_cancel_left₀ (nat_pos n).ne']
    rw [he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => min_le_left _ _)
      (inv_pos.mpr (nat_pos n)).le) _
  have hlog := Real.log_le_sub_one_of_pos (div_pos hμ ha)
  rw [Real.log_div hμ.ne' ha.ne'] at hlog
  have hmid : mu s K / a - 1 ≤ b*a⁻¹ := by
    rw [← div_eq_mul_inv,show mu s K / a - 1 = (mu s K - a)/a by rw [sub_div,div_self ha.ne']]
    exact div_le_div_of_nonneg_right hfl ha.le
  have hy : b*a⁻¹ ≤ (4*δ)⁻¹ * b^2 + δ*(a⁻¹)^2 := by
    field_simp
    linarith only [sq_nonneg (a*b-2*δ)]
  have hu := mul_le_mul_of_nonneg_left (inverse_average s ω) hδ.le
  change Real.log _ ≤ Real.log a + (4*δ)⁻¹ * b^2 + _
  change δ*a⁻¹ ^ 2 ≤ _ at hu
  linarith only [hlog,hmid,hy,hu]

end DualClock
