import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-! The strict derivative of the cost in residual coordinates controls differences
between *two* varying points. Consequently the zero-residual branch is minimizing
on a whole neighbourhood, not just stationary along a fixed arc. -/

open Filter Topology
noncomputable section
namespace Fawzi.A

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compare a varying feasible residual to zero, with the parameter held fixed. -/
theorem cone_cost_comparison {G : ℝ × E → ℝ} {L : E →L[ℝ] ℝ}
    {C : Set E} {c : ℝ} (hc : 0 < c)
    (hC : ∀ y ∈ C, 2 * c * ‖y‖ ≤ L y)
    (hG : HasStrictFDerivAt G (L.comp (.snd ℝ ℝ E)) 0) :
    ∀ᶠ p : ℝ × E in 𝓝 0, p.2 ∈ C → G (p.1, 0) + L p.2 / 2 ≤ G p := by
  have ht : Tendsto (fun p : ℝ × E => (p, (p.1, (0 : E)))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds (continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually (hG.isLittleO.def hc)] with p hp h
  change ‖G p - G (p.1, 0) - L (p.2 - 0)‖ ≤ c * ‖p - (p.1, (0 : E))‖ at hp
  rw [sub_zero, Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    sub_self, norm_zero, sub_zero, max_eq_right (norm_nonneg _)] at hp
  linarith [neg_le_of_abs_le hp, hC _ h]

/-- The local inverse theorem plus a cone estimate. F is the residual, J the original
cost, and L the first variation of J. No regularity of the cone boundary is needed. -/
theorem residual_minimum [CompleteSpace E] {F : ℝ × E → E} {J : E → ℝ}
    {L : E →L[ℝ] ℝ} {C : Set E} {c : ℝ} (hc : 0 < c)
    (hC : ∀ y ∈ C, 2 * c * ‖y‖ ≤ L y) (h0 : F 0 = 0)
    (hF : HasStrictFDerivAt F (.snd ℝ ℝ E) 0)
    (hJ : HasStrictFDerivAt J L 0) :
    ∃ φ : ℝ → E, φ 0 = 0 ∧ Tendsto φ (𝓝 0) (𝓝 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), F (x, φ x) = 0) ∧
      (∀ᶠ p : ℝ × E in 𝓝 0, F p ∈ C → J (φ p.1) + L (F p) / 2 ≤ J p.2) := by
  let f := fun p : ℝ × E => (p.1, F p)
  let e := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have hf0 : f 0 = 0 := Prod.ext rfl h0
  have hf : HasStrictFDerivAt f (e : ℝ × E →L[ℝ] ℝ × E) 0 :=
    hasStrictFDerivAt_fst.prodMk hF
  let g := hf.localInverse f e 0
  have hg0 : g 0 = 0 := by simpa only [hf0] using hf.localInverse_apply_image
  have hg : HasStrictFDerivAt g (e.symm : ℝ × E →L[ℝ] ℝ × E) 0 := by
    simpa only [hf0] using hf.to_localInverse
  have hgi : ∀ᶠ q in 𝓝 (0 : ℝ × E), f (g q) = q := by
    simpa only [hf0] using hf.eventually_right_inverse
  have ha : Tendsto (fun x : ℝ => (x, (0 : E))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg.continuousAt.tendsto
  refine ⟨fun x => (g (x, 0)).2, congrArg Prod.snd hg0,
    continuous_snd.continuousAt.tendsto.comp (hgt.comp ha), ?_, ?_⟩
  · filter_upwards [ha.eventually hgi] with x hx
    change ((g (x, 0)).1, F (g (x, 0))) = (x, (0 : E)) at hx
    have h := congrArg Prod.fst hx
    change (g (x, 0)).1 = x at h
    exact (congrArg (fun y => F (y, (g (x, 0)).2)) h).symm.trans (congrArg Prod.snd hx)
  · have hd : HasStrictFDerivAt J L (g 0).2 := by rw [hg0]; exact hJ
    have hG : HasStrictFDerivAt (fun p => J (g p).2) (L.comp (.snd ℝ ℝ E)) 0 :=
      hd.comp 0 hg.snd
    have hft : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf0] using hf.continuousAt.tendsto
    filter_upwards [hft.eventually (cone_cost_comparison hc hC hG), hf.eventually_left_inverse]
      with p hp hpg h
    have hgf : g (f p) = p := hpg
    have hh := hp h
    rw [hgf] at hh
    exact hh

end Fawzi.A

