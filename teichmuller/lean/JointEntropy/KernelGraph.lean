import JointEntropy.KernelCosts
import JointEntropy.KernelTail

/-! Integration over the physical height variable. Absolute integrability
is derived from the one-dimensional tail identity before any Fubini swap.
Equality at the cutoff matters for the pool definition, but is a null set
for each cell, including a cell of height zero. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid
variable {d m : ℕ} {p : ℝ} {c : Pt d}

private theorem cell_power_continuous (hp : 1 < p) (x : Cell d m) (c : Pt d) :
    Continuous (fun u => powerSum p c (point x u)) := by
  have hpt : Continuous (point x) := by unfold point; fun_prop
  have hpw : Continuous (powerSum p c) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul
      ((continuous_apply k).abs.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))
  exact hpw.comp hpt

/-- Integrating a single cell with a fixed height. -/
theorem avg_layer_tail (hp : 1 < p) (hc : 0 ≤ c) (x : Cell d m)
    {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun t => avg x (layerLoss p c t)) (Ioi v) ∧
    (∫ t in Ioi v, avg x (layerLoss p c t)) = avg x (rootCost p c v) - v := by
  let Z := fun u => powerSum p c (point x u)
  let F := fun (u : Pt d) (t : ℝ) => shade p (Z u) (1/t)
  have hz (u : Pt d) : 0 ≤ Z u := powerSum_nonneg p hc _
  have hcZ : Continuous Z := cell_power_continuous hp x c
  have hcR : Continuous (fun u => rootCost p c v (point x u)) :=
    (continuous_const.add hcZ).rpow_const (fun _ => Or.inr
      (div_nonneg zero_le_one (zero_lt_one.trans hp).le))
  have hm : Measurable (uncurry F) := by
    have hdiv : Measurable (fun z : Pt d × ℝ => 1/z.2) := measurable_const.div measurable_snd
    exact measurable_const.sub ((measurable_const.add
      ((hcZ.measurable.comp measurable_fst).mul (hdiv.pow_const p))).pow_const (-gamma p))
  have htail (u : Pt d) : IntegrableOn (F u) (Ioi v) ∧
      (∫ t in Ioi v, F u t) = rootCost p c v (point x u) - v :=
    shade_tail hp (hz u) hv
  have hi : Integrable (uncurry F) ((volume.restrict (unit d)).prod (volume.restrict (Ioi v))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall (fun u => (htail u).1), ?_⟩
    refine (unit_integrable (hcR.sub (continuous_const (y := v)))).congr ?_
    filter_upwards with u
    change rootCost p c v (point x u) - v = ∫ t in Ioi v, ‖F u t‖
    rw [← (htail u).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn : 0 ≤ F u t := shade_nonneg hp (hz u)
      (one_div_nonneg.mpr (hv.trans (mem_Ioi.mp ht).le))
    exact (Real.norm_of_nonneg hn).symm
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ t in Ioi v, ∫ u in unit d, F u t) = _
  rw [← integral_integral_swap hi]
  simp_rw [fun u => (htail u).2]
  rw [integral_sub (unit_integrable hcR) (unit_integrable continuous_const),
    setIntegral_const, measureReal_def, unit_volume, ENNReal.toReal_one, one_smul]
  rfl

private theorem cell_layer (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) (x : Cell d m) :
    let f := fun t => (pool E v t).indicator (fun y => avg y (layerLoss p c t)) x
    IntegrableOn f (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), f t) =
      E.indicator (fun y => avg y (rootCost p c (v y))) x - E.indicator v x := by
  classical
  intro f
  by_cases hx : x ∈ E
  · let H := fun t => avg x (layerLoss p c t)
    obtain ⟨hi, htail⟩ := avg_layer_tail hp hc x (hv x)
    have he : f =ᵐ[volume.restrict (Ioi (0:ℝ))] (Ioi (v x)).indicator H := by
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (v x))] with t ht
      have hiff : v x ≤ t ↔ v x < t := ⟨fun h => lt_of_le_of_ne h ht.symm, le_of_lt⟩
      simp only [f, H, pool, indicator_apply, mem_ofPred_eq, hx, true_and, mem_Ioi, hiff]
    refine ⟨(hi.integrable_indicator measurableSet_Ioi).restrict.congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi (hv x)),
      indicator_of_mem hx, indicator_of_mem hx]
    exact htail
  · have hz : f = 0 := by
      funext t
      simp [f, pool, hx]
    rw [hz]
    exact ⟨integrable_zero _ _ _, by simp [hx]⟩

theorem graph_layers (hp : 1 < p) (hc : 0 ≤ c)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    IntegrableOn (fun t => weightSum (fun x => avg x (layerLoss p c t)) (pool E v t)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), weightSum (fun x => avg x (layerLoss p c t)) (pool E v t)) =
      graphPay p c E v - blockVolume E v := by
  let f := fun (x : Cell d m) t => (pool E v t).indicator (fun y => avg y (layerLoss p c t)) x
  have hi (x : Cell d m) (_ : x ∈ Finset.univ) :
      Integrable (f x) (volume.restrict (Ioi (0:ℝ))) := (cell_layer hp hc E v hv x).1
  refine ⟨integrable_finsetSum Finset.univ hi, ?_⟩
  unfold graphPay blockVolume weightSum
  rw [← Finset.sum_sub_distrib]
  exact (integral_finsetSum _ hi).trans (Finset.sum_congr rfl fun x _ =>
    (cell_layer hp hc E v hv x).2)

end JointEntropy.Grid

