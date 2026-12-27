import JointEntropy.Problem
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactly supported C¹ tests determine the derivative measure. Thus all
the quantities used to compare regions descend to Lebesgue-a.e. carriers,
including regions whose perimeter is infinite. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology
namespace Teichmuller

variable {n : ℕ}

/-- On a bounded open set U choose a smooth g with support U and values
in [0,1]. Then 1-(1-g)^k converges boundedly to the indicator of U.
This avoids choosing a regular boundary for the sets used to test measures. -/
theorem measure_eq_of_test_eq {μ ν : Measure (Point n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Point n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  apply Measure.OuterRegular.ext_isOpen_isBounded
  intro U hU hb
  obtain ⟨g, hs, hg, hr⟩ := hU.exists_contDiff_support_eq (n := 1)
  let φ (k : ℕ) (x : Point n) := 1 - (1 - g x)^k
  have hd (k : ℕ) : ContDiff ℝ 1 (φ k) :=
    contDiff_const.sub ((contDiff_const.sub hg).pow k)
  have hz (x : Point n) (hx : x ∉ U) (k : ℕ) : φ k x = 0 := by
    have hx' : g x = 0 := notMem_support.mp (hs.symm ▸ hx)
    simp [φ, hx']
  have hc (k : ℕ) : HasCompactSupport (φ k) := by
    refine HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure ?_
    exact fun x hx => subset_closure (by_contra fun hxu => hx (hz x hxu k))
  have hlim (ρ : Measure (Point n)) [IsFiniteMeasure ρ] :
      Tendsto (fun k => ∫ x, φ k x ∂ρ) atTop (𝓝 (ρ.real U)) := by
    rw [← integral_indicator_one hU.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun k => (hd k).continuous.aestronglyMeasurable
    · exact integrable_const _
    · intro k
      filter_upwards with x
      obtain ⟨ha, hb'⟩ := hr (mem_range_self x)
      have h0 := sub_nonneg.mpr hb'
      have h1 := sub_le_self (1:ℝ) ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1))]
      exact sub_le_self _ (pow_nonneg h0 k)
    · filter_upwards with x
      by_cases hx : x ∈ U
      · have hn : g x ≠ 0 := mem_support.mp (hs.symm ▸ hx)
        obtain ⟨ha, hb'⟩ := hr (mem_range_self x)
        have hlt := sub_lt_self (1:ℝ) (lt_of_le_of_ne ha (Ne.symm hn))
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb') hlt
        simpa only [indicator_of_mem hx, Pi.one_apply, sub_zero] using ht.const_sub 1
      · simp [indicator_of_notMem hx, hz x hx]
  have he : (fun k => ∫ x, φ k x ∂μ) = (fun k => ∫ x, φ k x ∂ν) :=
    funext fun k => h _ (hd k) (hc k)
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique (hlim μ) (he.symm ▸ hlim ν)

theorem signedMeasure_eq_of_pairing_eq {σ τ : SignedMeasure (Point n)}
    (h : ∀ φ : Point n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      pairing σ φ = pairing τ φ) : σ = τ := by
  have he : σ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart =
      τ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
    apply measure_eq_of_test_eq
    intro φ hd hc
    have hi (μ : Measure (Point n)) [IsFiniteMeasure μ] : Integrable φ μ :=
      hd.continuous.integrable_of_hasCompactSupport hc
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    have hφ := h φ hd hc
    unfold pairing at hφ
    linarith only [hφ]
  refine VectorMeasure.ext fun S hS => ?_
  rw [σ.apply_eq_posPart_real_sub_negPart_real hS, τ.apply_eq_posPart_real_sub_negPart_real hS]
  have hreal := congrArg (fun μ : Measure (Point n) => μ.real S) he
  simp only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  linarith only [hreal]

variable {E F : Set (Point n)} {i : Fin n} {σ τ : SignedMeasure (Point n)}

theorem IsDerivative.unique (hσ : IsDerivative E i σ) (hτ : IsDerivative E i τ) : σ = τ :=
  signedMeasure_eq_of_pairing_eq fun φ hd hc => (hσ φ hd hc).trans (hτ φ hd hc).symm

theorem IsDerivative.congr (hσ : IsDerivative E i σ) (h : E =ᵐ[volume] F) :
    IsDerivative F i σ := by
  intro φ hd hc
  rw [hσ φ hd hc, Measure.restrict_congr_set h]

variable {B C : Region n}

theorem derivative_eq_of_ae_eq (h : B.carrier =ᵐ[volume] C.carrier) :
    B.derivative = C.derivative :=
  funext fun j => ((B.ibp j).congr h).unique (C.ibp j)

theorem perimeter_congr (a : Table n) (p : ℝ) (h : B.carrier =ᵐ[volume] C.carrier) :
    perimeter a p B = perimeter a p C := by
  unfold perimeter
  rw [derivative_eq_of_ae_eq h]

theorem cost_congr (a : Table n) (p : ℝ) (h : B.carrier =ᵐ[volume] C.carrier) :
    cost a p B = cost a p C := by
  rw [cost, cost, perimeter_congr a p h, measure_congr h]

theorem IsBox.congr (hB : IsBox B) (h : B.carrier =ᵐ[volume] C.carrier) : IsBox C := by
  obtain ⟨l, u, hu, hl⟩ := hB
  exact ⟨l, u, hu, h.symm.trans hl⟩

end Teichmuller
