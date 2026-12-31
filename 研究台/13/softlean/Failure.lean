/-
SPDX-License-Identifier: Apache-2.0
One fixed channel and a uniform certificate over different minimizing channels.
-/
import IndependentBlocks

open Filter Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice.System

variable {C X : Type} [Fintype C] [Fintype X] (s : System C X)

def RandomRow (r : Rows C X) := ∃ c x, 0 < (r c).mass x ∧ (r c).mass x < 1

theorem noise_positive {r : Rows C X} (h : RandomRow r) : 0 < s.inputNoise r := by
  obtain ⟨c,x,hx,hl⟩ := h
  have hp : 0 < (r c).H := by
    have he : (r c).H = (r c).E (fun y => -Real.log ((r c).mass y)) := by
      simp only [H,E,mul_neg,sum_neg_distrib]
    rw [he]
    exact (r c).E_pos (fun y =>
      neg_nonneg.mpr (Real.log_nonpos ((r c).nonneg y) (mass_one _ _))) hx
      (neg_pos.mpr (Real.log_neg hx hl))
  exact s.w.E_pos (f := fun a => (r a).H) (fun a => (r a).H_nonneg) (s.positive c) hp

variable [DecidableEq X]

theorem random_signal {r : Rows C X} (hr : RandomRow r) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ z, s.Witness r ρ z := by
  obtain ⟨h₀,h₁,x,hx⟩ := s.signal r (s.noise_positive hr) le_rfl (le_refl _)
  exact ⟨_,h₀,h₁,_,hx⟩

omit [DecidableEq X] in
/-- The witness can be replaced by a unit variance witness. -/
theorem normalize {r : Rows C X} {ρ : ℝ} {z : X → ℝ} (hz : s.Witness r ρ z) :
    ∃ y : X → ℝ, s.Witness r ρ y ∧ variance (s.marginal r) y = 1 := by
  let a := (Real.sqrt (variance (s.marginal r) z))⁻¹
  have hh {Y : Type} [Fintype Y] (p : Law Y) (f : Y → ℝ) :
      variance p (fun x => a * f x) = a^2 * variance p f := by
    simp only [variance,mul_pow,E_mul]
    ring
  have hv : variance (s.marginal r) (fun x => a*z x) = 1 := by
    rw [hh]
    unfold a
    rw [inv_pow,Real.sq_sqrt hz.2.1.le,inv_mul_cancel₀ hz.2.1.ne']
  have hb : s.between r (fun x => a*z x) = a^2 * s.between r z := by
    change variance s.w (fun c => (r c).E (fun x => a * z x)) = _
    simp only [E_mul]
    exact hh s.w (condMean r z)
  refine ⟨_,⟨?_,by rw [hv]; exact one_pos,?_⟩,hv⟩
  · rw [E_mul,hz.1,mul_zero]
  · rw [hb,hh,mul_left_comm ρ]
    exact mul_le_mul_of_nonneg_left hz.2.2 (sq_nonneg _)

/-- A per-channel threshold with an indicator-derived, centered, normalized test. -/
theorem single_failure {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    {r : Rows C X} (hr : s.Optimal θ r) (hnoise : RandomRow r) :
    ∃ (ρ : ℝ) (z : X → ℝ), θ ≤ ρ ∧ ρ < 1 ∧
      (s.marginal r).E z = 0 ∧ variance (s.marginal r) z = 1 ∧ s.between r z = ρ ∧
      (∀ N : ℕ, 0 < N → ρ^N < θ →
        (s.block N).price θ < (s.block N).cost θ (independent (fun _ => r))) ∧
      (∀ᶠ N : ℕ in atTop, ρ^N < θ) := by
  obtain ⟨r₀,_,h₀',z₀,hw⟩ := s.random_signal hnoise
  obtain ⟨z,hz,hv⟩ := s.normalize hw
  let ρ := s.between r z
  have hρ : ρ < 1 := by
    have hh := hz.2.2
    rw [hv,mul_one] at hh
    exact hh.trans_lt h₀'
  have ht : θ ≤ ρ := by
    have h := s.spectral h₁ hr z
    rw [hv,mul_one] at h
    exact h
  refine ⟨ρ,z,ht,hρ,hz.1,hv,rfl,?_,?_⟩
  · intro N hn h
    exact s.product_failure hn h₁ (fun _ => hr.1) (z := fun _ => z) (ρ := fun _ => ρ)
      (fun _ => ⟨hz.1,hz.2.1,by rw [hv,mul_one]⟩)
      (by simpa only [prod_const,card_univ,Fintype.card_fin] using h)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (h₀.le.trans ht) hρ).eventually
      (gt_mem_nhds h₀)

/-- A single explicit threshold works simultaneously for *different* channels
at every position. The direct competitor is their actual independent product. -/
theorem uniform_failure {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hgap : s.price θ < s.price 1)
    {N : ℕ} (hn : 0 < N) (hN : (s.rate θ)^N < θ)
    (r : Fin N → Rows C X) (hr : ∀ i, s.Optimal θ (r i)) :
    (s.block N).allowed (independent r) ∧
    (s.block N).cost θ (independent r) = (N : ℝ) * s.price θ ∧
    (s.block N).price θ < (s.block N).cost θ (independent r) := by
  choose z hz using fun i => (s.optimal_signal h₀ h₁ hgap (hr i)).2.2
  have ha : ∀ i, s.allowed (r i) := fun i => (hr i).1
  refine ⟨s.independent_allowed ha,?_,s.product_failure hn h₁ ha hz ?_⟩
  · rw [s.independent_cost]
    simp only [fun i => (hr i).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · simpa only [prod_const,card_univ,Fintype.card_fin] using hN

theorem eventually_failure {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1)
    (hgap : s.price θ < s.price 1) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Fin N → Rows C X, (∀ i, s.Optimal θ (r i)) →
      (s.block N).price θ < (s.block N).cost θ (independent r) := by
  obtain ⟨r,hr⟩ := s.attained θ
  obtain ⟨ha,hb,_⟩ := s.optimal_signal h₀ h₁ hgap hr
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).eventually (gt_mem_nhds h₀)]
    with N hn hN
  exact fun q hq => (s.uniform_failure h₀ h₁ hgap hn hN q hq).2.2

end SoftPrice.System
