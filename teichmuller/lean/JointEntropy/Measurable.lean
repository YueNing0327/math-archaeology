import JointEntropy.Prefix
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Measurability and integrability of the row-height function.
For true initial intervals, a countable set of endpoints suffices, even if
the column measure has atoms. Approximation is from the left because the
intervals are open. -/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology

namespace JointEntropy

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : ℝ}

private theorem norm_diffCost_le {a b : ℝ} (hρ : 0 ≤ ρ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖diffCost (1/2) ρ a b‖ ≤ 1/2 + ρ := by
  have hab := sub_nonneg.mpr hb.2
  have hba := sub_nonneg.mpr ha.2
  have hnn : 0 ≤ diffCost (1/2) ρ a b :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha.1 hab))
      (mul_nonneg hρ (mul_nonneg hb.1 hba))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact add_le_add
    (mul_le_of_le_one_right (by norm_num) ((mul_le_of_le_one_right ha.1 (sub_le_self _ hb.1)).trans ha.2))
    (mul_le_of_le_one_right hρ ((mul_le_of_le_one_right hb.1 (sub_le_self _ ha.1)).trans hb.2))

variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
  {k : I → X → ℝ} {f : Y → X → ℝ}

theorem prefixHeight_bound [Nonempty I] {u : X → ℝ}
    (hρ : 0 ≤ ρ) (hk01 : ∀ i x, k i x ∈ Icc (0 : ℝ) 1)
    (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    ‖prefixHeight μ ρ k u‖ ≤ (1/2 + ρ) * μ.real univ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [Real.norm_eq_abs, abs_of_nonneg (prefixHeight_nonneg hρ hk01 hu01)]
  refine (prefixHeight_le hρ hk01 hu01 i).trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (.of_forall fun x =>
    norm_diffCost_le hρ (hu01 x) (hk01 i x))

/-- On finite row and column spaces, measurability suffices. -/
theorem prefixHeight_integrable [Nonempty I]
    (hρ : 0 ≤ ρ) (hk01 : ∀ i x, k i x ∈ Icc (0 : ℝ) 1)
    (hf01 : ∀ y x, f y x ∈ Icc (0 : ℝ) 1)
    (hm : Measurable (fun y => prefixHeight μ ρ k (f y))) :
    Integrable (fun y => prefixHeight μ ρ k (f y)) ν :=
  Integrable.of_bound hm.aestronglyMeasurable _ (.of_forall fun y =>
    prefixHeight_bound hρ hk01 (hf01 y))

private theorem measurable_diffCost {u s : X → ℝ} (hu : Measurable u) (hs : Measurable s) :
    Measurable (fun x => diffCost (1/2) ρ (u x) (s x)) :=
  (measurable_const.mul (hu.mul (measurable_const.sub hs))).add
    (measurable_const.mul (hs.mul (measurable_const.sub hu)))

theorem prefixHeight_measurable_countable [Countable I]
    (hk : ∀ i, Measurable (k i)) (hf : Measurable (uncurry f)) :
    Measurable (fun y => prefixHeight μ ρ k (f y)) := by
  unfold prefixHeight
  refine Measurable.iInf fun i => ?_
  have hm : StronglyMeasurable
      (uncurry (fun y x => diffCost (1/2) ρ (f y x) (k i x))) :=
    (measurable_diffCost hf ((hk i).comp measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

variable {ξ : Measure ℝ} [IsFiniteMeasure ξ]

private def rationalEndpoint (q : ℚ) : Ici (0 : ℝ) := ⟨max 0 (q : ℝ), le_max_left (0:ℝ) (q : ℝ)⟩

private theorem approx_initial {s : Ici (0 : ℝ)} {r : ℕ → ℚ}
    (hr : ∀ n, (r n : ℝ) < s.val)
    (ht : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 s.val)) (x : ℝ) :
    ∀ᶠ n in atTop, initialRow (rationalEndpoint (r n)) x = initialRow s x := by
  by_cases hx : x ∈ Ioo 0 s.val
  · filter_upwards [ht.eventually_const_lt hx.2] with n hn
    have hx' : x ∈ Ioo 0 (rationalEndpoint (r n)).val :=
      ⟨hx.1, hn.trans_le (le_max_right (0:ℝ) (r n : ℝ))⟩
    simp [initialRow, rowIndicator, hx, hx']
  · filter_upwards with n
    have hx' : x ∉ Ioo 0 (rationalEndpoint (r n)).val := fun h =>
      hx ⟨h.1, h.2.trans_le (max_le s.property (hr n).le)⟩
    simp [initialRow, rowIndicator, hx, hx']

private theorem initialRow_measurable (s : Ici (0 : ℝ)) : Measurable (initialRow s) :=
  measurable_const.indicator measurableSet_Ioo

/-- Rational cuts (including the empty one) give exactly the same infimum. -/
private theorem prefixHeight_rational {u : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hu : Measurable u) (hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    prefixHeight ξ ρ initialRow u =
      prefixHeight ξ ρ (fun q => initialRow (rationalEndpoint q)) u := by
  apply le_antisymm
  · exact le_ciInf fun q => prefixHeight_le hρ initialRow_mem hu01 (rationalEndpoint q)
  refine le_ciInf fun s => ?_
  obtain ⟨r, _, hr, ht⟩ := Real.exists_seq_rat_strictMono_tendsto s.val
  let F (n : ℕ) (x : ℝ) := diffCost (1/2) ρ (u x) (initialRow (rationalEndpoint (r n)) x)
  have hl : Tendsto (fun n => ∫ x, F n x ∂ξ) atTop
      (𝓝 (∫ x, diffCost (1/2) ρ (u x) (initialRow s x) ∂ξ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1/2 + ρ)
    · exact fun _ => (measurable_diffCost hu (initialRow_measurable _)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => .of_forall fun x => norm_diffCost_le hρ (hu01 x) (initialRow_mem _ _)
    · filter_upwards with x
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [approx_initial (s := s) hr ht x] with n hn
      simp only [F, hn]
  exact ge_of_tendsto hl (.of_forall fun n =>
    prefixHeight_le hρ (fun q => initialRow_mem (rationalEndpoint q)) hu01 (r n))

/-- No measurability of an optimizing endpoint is assumed. -/
theorem initialHeight_measurable {g : Y → ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hg : Measurable (uncurry g))
    (hg01 : ∀ y x, g y x ∈ Icc (0 : ℝ) 1) :
    Measurable (fun y => prefixHeight ξ ρ initialRow (g y)) := by
  have heq (y : Y) := prefixHeight_rational (ξ := ξ) (u := g y) hρ
    (hg.comp measurable_prodMk_left) (hg01 y)
  simp_rw [heq]
  exact prefixHeight_measurable_countable (fun _ => initialRow_measurable _) hg

theorem initialHeight_integrable {g : Y → ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hg : Measurable (uncurry g))
    (hg01 : ∀ y x, g y x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y => prefixHeight ξ ρ initialRow (g y)) ν :=
  prefixHeight_integrable hρ initialRow_mem hg01 (initialHeight_measurable hρ hg hg01)

end JointEntropy
