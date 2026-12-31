/-
SPDX-License-Identifier: Apache-2.0
A quantitative route from a bounded truncation to convergence of the
expected logarithm. The original exponential need not have finite variance.
-/
import Truncation

open Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace DualClock

def squareCost (s : ℝ) (K : ℕ) := ∫ x, fluct s K x ^ 2 ∂raw

theorem average_lower (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s)
    {K : ℕ} (hμ : 0 < mu s K) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (mu s K) ≤ Λ n s + (4*δ)⁻¹ * (squareCost s K / n) + δ * mg (-2*s) := by
  have hm : -2*s < 1 := by linarith only [hs]
  have hf := second_moment (n := n) (fluct_int s K) (fluct_sq s K) (fluct_zero s K)
  have hg := (avg_int (n := n) (score_int hm)).const_mul δ
  have hi := hf.1.const_mul (4*δ)⁻¹
  have hl := Λ_integral n s
  have h₁ : Integrable (fun ω => Real.log (avg n (expScore s) ω) +
      (4*δ)⁻¹ * (avg n (fluct s K) ω)^2) (clock n) := hl.1.add hi
  have h₂ : Integrable (fun ω => Real.log (avg n (expScore s) ω) +
      (4*δ)⁻¹ * (avg n (fluct s K) ω)^2 + δ*avg n (expScore (-2*s)) ω) (clock n) :=
    h₁.add hg
  have he := integral_mono (integrable_const _) h₂ (point_lower s hμ hδ)
  rw [integral_const,probReal_univ,one_smul,integral_add h₁ hg,integral_add hl.1 hi,
    integral_const_mul,integral_const_mul,hl.2,hf.2,avg_exp_mean n hm] at he
  exact he

theorem eventually_large {s a : ℝ} (hs : 0 < s) (h1 : s < 1) (ha : a < Λinf s) :
    ∀ᶠ n : ℕ in atTop, a < Λ (n+1) s := by
  have ht := (Real.continuousAt_log (mg_pos h1).ne').tendsto.comp (mu_limit h1)
  rw [log_mg h1] at ht
  obtain ⟨K,hK,hμ⟩ := ((ht.eventually (lt_mem_nhds ha)).and
    ((mu_limit h1).eventually (lt_mem_nhds (mg_pos h1)))).exists
  change a < Real.log (mu s K) at hK
  have hm := mg_pos (s := -2*s) (by linarith only [hs])
  let δ := ((Real.log (mu s K) - a) / 2) / mg (-2*s)
  have hd : 0 < δ := div_pos (half_pos (sub_pos.mpr hK)) hm
  have he : δ*mg (-2*s) = (Real.log (mu s K)-a)/2 := div_mul_cancel₀ _ hm.ne'
  have hn := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1)
  have hsmall : Tendsto (fun i : ℕ => (4*δ)⁻¹ * (squareCost s K / (i+1 : ℕ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4*δ)⁻¹)).mul
      (tendsto_const_nhds (x := squareCost s K) |>.div_atTop hn)
  filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hK)))] with n h
  linarith only [he,h,average_lower (n+1) hs hμ hd]

/-- The true first-moment range 0 < s < 1, without an s < 1/2 restriction. -/
theorem Λ_limit {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    Tendsto (fun n : ℕ => Λ (n+1) s) atTop (𝓝 (Λinf s)) := by
  rw [tendsto_order]
  exact ⟨fun _ ha => eventually_large hs h1 ha,
    fun _ ha => Eventually.of_forall fun n => (strict_Jensen (n+1) hs h1).trans ha⟩

end DualClock
