import JointEntropy.AdaptiveCashBase
import JointEntropy.TransferMean
import JointEntropy.KernelAverage
import JointEntropy.KernelGraph

/-! In the adaptive comparison the physical layer charge must stay
independent of the chosen cutoff. Integrate that charge in either order,
then pay for it from the exact root-cost layers. -/

noncomputable section
open Set MeasureTheory Function
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} {p : ℝ} {c : Pt d}

private def charge (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) (u : Pt d) (t : ℝ) :=
  coeff p c u k * (width E v k x t * shade p (powerSum p c u) (width E v k x t/t))

private theorem charge_measurable (hp : 1 < p) (c : Pt d) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :
    Measurable (uncurry (charge p c E v k x)) := by
  have hZ : Measurable (powerSum p c) :=
    Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const (a := c j)).mul ((continuous_apply j).abs.measurable.pow_const p)
  have hw : Measurable (fun z : Pt d × ℝ => width E v k x z.2) :=
    (width_measurable E v k x).comp measurable_snd
  exact ((coeff_measurable hp c k).comp measurable_fst).mul (hw.mul
    (shade_eval_measurable (hZ.comp measurable_fst) (hw.div measurable_snd) p))

private theorem charge_income (p : ℝ) (c : Pt d) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) (u : Pt d) :
    (∫ t in Ioi (0:ℝ), charge p c E v k x u t) =
      coeff p c u k * income p (powerSum p c u) E v k x := by
  rw [income, ← integral_const_mul]
  rfl

theorem collected_integrable (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :
    IntegrableOn (fun u => coeff p c u k * income p (powerSum p c u) E v k x) (unit d) := by
  have hm : Measurable (fun u => ∫ t in Ioi (0:ℝ), charge p c E v k x u t) :=
    (charge_measurable hp c E v k x).stronglyMeasurable.integral_prod_right.measurable
  simp_rw [charge_income] at hm
  refine (zeroMarginal_integrable hp hc k).integrable.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun u => mul_nonneg (coeff_bounds p hc u k).1
      (income_nonneg hp (powerSum_nonneg p hc u) E v k x)) ?_
  exact .of_forall fun u => mul_le_mul_of_nonneg_left
    (income_le hp (powerSum_nonneg p hc u) E v k x) (coeff_bounds p hc u k).1

/-- Fubini on one line. Neither the scale nor the scale's measurability
is needed for this identity. -/
theorem collected_layers (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :
    let f := fun t => width E v k x t * tax p c k (width E v k x t/t)
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ t in Ioi (0:ℝ), f t) = collected p c E v k x := by
  intro f
  let F := charge p c E v k x
  have hi : Integrable (uncurry F) ((volume.restrict (unit d)).prod
      (volume.restrict (Ioi (0:ℝ)))) := by
    refine (integrable_prod_iff (charge_measurable hp c E v k x).aestronglyMeasurable).mpr
      ⟨.of_forall (fun u => (income_integrable hp (powerSum_nonneg p hc u) E v k x).const_mul
        (coeff p c u k)), ?_⟩
    refine (collected_integrable hp hc E v k x).integrable.congr ?_
    filter_upwards with u
    change coeff p c u k * income p (powerSum p c u) E v k x = ∫ t in Ioi (0:ℝ), ‖F u t‖
    rw [← charge_income]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hw : 0 ≤ width E v k x t := (frac_mem _).1
    have hn : 0 ≤ F u t := mul_nonneg (coeff_bounds p hc u k).1
      (mul_nonneg hw (shade_nonneg hp (powerSum_nonneg p hc u) (div_nonneg hw (mem_Ioi.mp ht).le)))
    exact (Real.norm_of_nonneg hn).symm
  have he : f = fun t => ∫ u in unit d, F u t := by
    funext t
    unfold f tax
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    exact mul_left_comm _ _ _
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi, collected]
  exact integral_congr_ae (.of_forall (charge_income p c E v k x))

/-- Pay exactly once for the physical graph. The sum in this bound
is over physical cuts; there is no chosen scale in the integrand. -/
theorem collected_bound [NeZero m] (hp : 1 < p) (hc : 0 ≤ c)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    blockVolume E v + (∑ k, ∑ x, collected p c E v k x) ≤ graphPay p c E v := by
  have hi (k : Fin d) (x : Cell d m) (_ : x ∈ Finset.univ) :=
    (collected_layers hp hc E v k x).1
  have hs (k : Fin d) (_ : k ∈ Finset.univ) := integrable_finsetSum Finset.univ (hi k)
  obtain ⟨hg,he⟩ := graph_layers hp hc E v hv
  have hb := integral_mono_ae (integrable_finsetSum Finset.univ hs) hg
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => kernel_layer hp hc ht (pool E v t))
  rw [he, integral_finsetSum _ hs] at hb
  simp_rw [fun k => integral_finsetSum _ (hi k), fun k x => (collected_layers hp hc E v k x).2] at hb
  exact le_sub_iff_add_le'.mp hb

end JointEntropy.Grid.Adaptive
