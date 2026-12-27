import JointEntropy.PentCapacitySplit
import JointEntropy.SiteClaim
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
open Site
variable {d m : ℕ} [NeZero m]
theorem fiber_int (E : Set (Cell d m)) (k : Fin d) (F : Set ℝ → ℝ) :
    IntegrableOn (fun u => F (fiber (region E) k u)) (unit d) := by
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set (box_cover d m)]
  change IntegrableOn _ (⋃ x : Cell d m, box x)
  rw [← Set.biUnion_univ,integrableOn_finite_biUnion (finite_univ)]
  intro x _
  have hf : volume (box x) ≠ ⊤ := measure_ne_top_of_subset (box_sub_unit x) (by rw [unit_volume];simp)
  refine (integrableOn_const (C := F (strip (line E k x))) hf).congr ?_
  filter_upwards [ae_restrict_mem (box_measurable x)] with u hu
  exact congrArg F (region_line E k hu).symm
theorem project (E : Set (Cell d m)) (k : Fin d) {a : ℝ} {f : Pt d → ℝ}
    (hf : IntegrableOn f (unit d))
    (h : ∀ u ∈ unit d, ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo (0:ℝ) 1 →
      a * lineB S ≤ ∫ t in S, f (update u k t)) :
    a * position E k ≤ (m:ℝ)^d * ∫ u in region E, f u := by
  have he : position E k = (m:ℝ)^d * ∫ u in unit d, lineB (fiber (region E) k u) := by
    rw [sum_unit_cells,position]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [B,Ramp.len,Ramp.cut,inter_eq_self_of_subset_left (strip_sub _),lineB]
  rw [he,mul_left_comm,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases d with
  | zero => exact k.elim0
  | succ d =>
    have hS := region_measurable E
    have hs := region_sub E
    let F := (region E).indicator f
    have hF : IntegrableOn F (unit (d+1)) := (hf.indicator hS)
    have hB := (fiber_int E k lineB).const_mul a
    rw [show (∫ u in region E, f u) = ∫ u in unit (d+1), F u by
      unfold F; rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_self_of_subset_left hs],
      unit_split_integrable hF k,unit_split_integrable hB k]
    refine integral_mono_ae (((unit_integrable_iff k _).mp hB).integral_prod_right)
      (((unit_integrable_iff k _).mp hF).integral_prod_right) ?_
    filter_upwards [ae_restrict_mem (unit_measurable d)] with y hy
    let u : Pt (d+1) := k.insertNth (1/2) y
    have hu : u ∈ unit (d+1) := by
      intro i _
      suffices h : ∀ j, u j ∈ Ioo (0:ℝ) 1 from h i
      rw [Fin.forall_iff_succAbove k]
      constructor
      · norm_num [u]
      · intro j; simpa only [u,Fin.insertNth_apply_succAbove] using hy j (mem_univ _)
    let S := fiber (region E) k u
    have hm := invoice_fiber_measurable hS k u
    have hsub := invoice_fiber_sub hs k u
    have h1 (t : ℝ) : fiber (region E) k (k.insertNth t y) = S := by
      simp only [S,u,fiber,Fin.update_insertNth]
    have h2 (t : ℝ) : F (k.insertNth t y) = S.indicator (fun r => f (update u k r)) t := by
      simp only [F,S,fiber,u,indicator_apply,mem_ofPred_eq,Fin.update_insertNth]
    simp only [h1,h2,setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left zero_le_one,
      one_smul]
    rw [setIntegral_indicator (show MeasurableSet S from hm),inter_eq_self_of_subset_right hsub]
    exact h u hu S hm hsub
end JointEntropy.Grid.PentCapacity
