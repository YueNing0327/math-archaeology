import JointEntropy.StableResidual
import JointEntropy.StableLimit
import JointEntropy.StableMoment

/-! A Pareto triangular array suffices for comparison. We only pass
expectations of fractional moments to the limit, never sample paths. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller.Mix
variable {n : ℕ} {θ a t : ℝ} {v : Point n}

theorem residual_bound (hθ : 0 < θ) (ht : θ < 1) (hv : 0 ≤ v) (N : ℕ) (h : 0 ≤ t) :
    residual θ N v t ∈ Icc (0:ℝ) (min 1 (factor θ * power θ v * t^θ)) := by
  have hsum := residual_sum N Finset.univ (fun j => gap θ (rate θ N * (t*v j)))
    (fun j => gap_mem hθ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (mul_nonneg h (hv j))))
  refine ⟨hsum.1, hsum.2.trans (min_le_min le_rfl ?_)⟩
  rw [power, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (gap_bound hθ ht (mul_nonneg h (hv j)) N).trans_eq ?_
  rw [Real.mul_rpow h (hv j)]
  ring

theorem residual_lim (hθ : 0 < θ) (ht : θ < 1) (hv : 0 ≤ v) (h : 0 ≤ t) :
    Tendsto (fun N => residual θ N v t) atTop (𝓝 (wave (factor θ * power θ v * t^θ))) := by
  unfold wave residual
  refine tendsto_const_nhds.sub ?_
  have he : -(factor θ * power θ v * t^θ) = ∑ j, -(factor θ*(t*v j)^θ) := by
    rw [power, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.mul_rpow h (hv j)]
    ring
  rw [he, Real.exp_sum]
  exact tendsto_finsetProd _ fun j _ => gap_lim hθ ht (mul_nonneg h (hv j))

theorem total_moment (ha : 0 < a) (haθ : a < θ) (ht : θ < 1) (hv : 0 ≤ v) :
    (∀ N : ℕ, Integrable (fun ω : Draw n N => (total θ v ω)^a) (law θ n N)) ∧
    Tendsto (fun N : ℕ => ∫ ω : Draw n N, (total θ v ω)^a ∂law θ n N) atTop
      (𝓝 (costFactor a θ * (power θ v)^(a/θ))) := by
  have hθ := ha.trans haθ
  have hC := mul_nonneg (factor_pos hθ ht).le (power_nonneg θ hv)
  have hb := kernel_bound ha haθ _ hC
  let F (N : ℕ) (t : ℝ) := residual θ N v t * t^(-a-1)
  have hm (N : ℕ) : Measurable (F N) :=
    (residual_measurable hθ _ _).mul (measurable_id'.pow_const _)
  have hu (N : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖F N t‖ ≤ min 1 (factor θ * power θ v * t^θ)*t^(-a-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    obtain ⟨h₁,h₂⟩ := residual_bound hθ ht hv N (mem_Ioi.mp ht').le
    have hn := Real.rpow_nonneg (mem_Ioi.mp ht').le (-a-1)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ hn)]
    exact mul_le_mul_of_nonneg_right h₂ hn
  have hpow (N : ℕ) :
      Integrable (fun ω : Draw n N => (total θ v ω)^a) (law θ n N) ∧
      (∫ ω : Draw n N, (total θ v ω)^a ∂law θ n N)*moment a 1 =
        ∫ t in Ioi (0:ℝ), F N t := by
    have := law_prob hθ n N
    have hme : Measurable (total θ v : Draw n N → ℝ) := by
      unfold total block; fun_prop
    have hi : IntegrableOn (F N) (Ioi 0) :=
      hb.integrable.mono' (hm N).aestronglyMeasurable (hu N)
    have he : F N =ᵐ[volume.restrict (Ioi (0:ℝ))]
        fun t => (∫ ω : Draw n N, wave (t * total θ v ω) ∂law θ n N)*t^(-a-1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      exact congrArg (fun x => x*t^(-a-1)) (residual_eq hθ hv N (mem_Ioi.mp ht').le)
    rw [integral_congr_ae he]
    exact laplace_moment ha (haθ.trans ht) hme (total_nonneg θ hv) (hi.integrable.congr he)
  refine ⟨fun N => (hpow N).1, ?_⟩
  have hlim : Tendsto (fun N => ∫ t in Ioi (0:ℝ), F N t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), wave (factor θ * power θ v * t^θ)*t^(-a-1))) := by
    apply tendsto_integral_of_dominated_convergence _ (fun N => (hm N).aestronglyMeasurable)
      hb.integrable hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact (residual_lim hθ ht hv (mem_Ioi.mp ht').le).mul_const _
  rw [moment_scale ha haθ hC, Real.mul_rpow (factor_pos hθ ht).le (power_nonneg θ hv)] at hlim
  have h := hlim.div_const (moment a 1)
  simp_rw [← (hpow _).2, mul_div_cancel_right₀ _ (moment_pos ha (haθ.trans ht)).ne'] at h
  convert h using 2
  unfold costFactor
  ring

end Teichmuller.Mix
