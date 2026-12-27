import JointEntropy.KernelOrder
import JointEntropy.KernelCosts
import JointEntropy.KernelBlock
import JointEntropy.KernelJensen

/-! Arbitrary grid sets, not necessarily order ideals. Here the incidence
kernel only needs ordinary line widths. All coordinates in Jensen's
inequality use the same point u of the averaging cube. -/
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ} [NeZero m] {p t : ℝ} {c : Pt d}

theorem mixed_lower (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (E : Set (Cell d m)) :
    weightSum (mixedValue E Finset.univ (layerLoss p c t)) E ≤
      weightSum (fun x => avg x (layerLoss p c t)) E := by
  let c' : Pt d := fun j => c j*(1/t)^p
  have hc' : 0 ≤ c' := fun j => mul_nonneg (hc j) (by positivity : 0 ≤ ((1:ℝ)/t)^p)
  let L := layerLoss p c t
  let g := fun x => 1-L x
  have he (x) : g x = disc p (powerSum p c' x) := by
    unfold g L layerLoss shade
    rw [sub_sub_cancel]
    congr 1
    unfold powerSum c'
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hl : Continuous L := layerLoss_continuous hp hc ht
  have hg : Continuous g := continuous_const.sub hl
  have hco : BoxComparison E (fun x => avg x g) := by
    apply BoxComparison.integral (μ := volume.restrict (unit d))
      (f := fun u x => g (point x u))
    · exact fun x => unit_integrable
        (hg.comp (show Continuous (point x) by unfold point; fun_prop))
    filter_upwards [ae_restrict_mem (unit_measurable d)] with u hu
    simp_rw [he]
    exact kernel_disc E hp hc' hu
  have hsub (f : Pt d → Pt d) (hf : Continuous f) :
      (∫ u in unit d, g (f u)) = 1-∫ u in unit d, L (f u) := by
    unfold g
    have hif : IntegrableOn (fun u => L (f u)) (unit d) := unit_integrable (hl.comp hf)
    rw [integral_sub (unit_integrable continuous_const) hif, setIntegral_const,
      measureReal_def, unit_volume, ENNReal.toReal_one, one_smul]
  have h₀ (x : Cell d m) : avg x g = 1-avg x L :=
    hsub (point x) (by unfold point; fun_prop)
  have h₁ (x : Cell d m) (hx : x ∈ E.toFinite.toFinset) :
      boxMean E (fun y => avg y g) x = 1-mixedValue E Finset.univ L x := by
    rw [boxMean_integral (E.toFinite.mem_toFinset.mp hx) hg, mixedValue]
    have he' (u : Pt d) : mixedPt E Finset.univ x u =
        fun j => u j * frac (line E j x) := by ext; simp [mixedPt]
    simp_rw [he']
    exact hsub _ (by fun_prop)
  rw [BoxComparison, weightSum_eq, weightSum_eq, Finset.sum_congr rfl h₁] at hco
  simp_rw [h₀, Finset.sum_sub_distrib] at hco
  rw [weightSum_eq, weightSum_eq]
  dsimp only [L] at hco
  linarith only [hco]

theorem kernel_layer (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t) (E : Set (Cell d m)) :
    (∑ k, ∑ x, frac (line E k x) * tax p c k (frac (line E k x)/t)) ≤
      weightSum (fun x => avg x (layerLoss p c t)) E := by
  refine le_trans ?_ (mixed_lower hp hc ht E)
  have hline (k : Fin d) :
      (∑ x, frac (line E k x) * tax p c k (frac (line E k x)/t)) =
        ∑ x ∈ E.toFinite.toFinset, tax p c k (frac (line E k x)/t) := by
    rw [← sum_line_density E k (fun A => tax p c k (frac A/t))]
    exact weightSum_eq _ _
  simp_rw [hline]
  rw [Finset.sum_comm, weightSum_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  have he (u : Pt d) : mixedPt E Finset.univ x u =
      fun j => u j * frac (line E j x) := by ext; simp [mixedPt]
  simp_rw [mixedValue, he]
  exact scale_jensen hp hc ht (l := fun j => frac (line E j x)) (fun _ => (frac_mem _).1)

end JointEntropy.Grid

