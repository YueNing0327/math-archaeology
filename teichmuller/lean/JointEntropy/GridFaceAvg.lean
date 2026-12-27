import JointEntropy.GridInvoiceDefs
import JointEntropy.FlowDefs

/-!
# Folding a signed box face to the positive unit cube

Projection deletes the fixed Dirac coordinate, and absolute value doubles
the measure of each remaining unit interval. Proving a measure identity
before integrating keeps the result valid for merely measurable functions.
-/
noncomputable section
open MeasureTheory Set Teichmuller
open scoped ENNReal
namespace JointEntropy.Grid

private theorem abs_interval :
    (volume.restrict (Ioo (-1:ℝ) 1)).map (fun x => |x|) =
      (2:ℝ≥0∞) • volume.restrict (Ioo (0:ℝ) 1) := by
  have hneg : (volume.restrict (Ioo (-1:ℝ) 0)).map Neg.neg =
      volume.restrict (Ioo (0:ℝ) 1) := by
    have hpre : Neg.neg ⁻¹' Ioo (0:ℝ) 1 = Ioo (-1:ℝ) 0 := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo,
      Measure.map_neg_eq_self]
  have he : (Ioo (-1:ℝ) 0 ∪ Ioo 0 1) =ᵐ[volume] Ioo (-1:ℝ) 1 := by
    rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (-1:ℝ) ≤ 0) zero_lt_one]
    refine Ioo_ae_eq_Ioc.union ?_
    filter_upwards with x
    rfl
  have hd : Disjoint (Ioo (-1:ℝ) 0) (Ioo 0 1) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le
  have hm : (fun x : ℝ => |x|) =ᵐ[volume.restrict (Ioo (-1:ℝ) 0)] Neg.neg :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => abs_of_neg hx.2
  have hp : (fun x : ℝ => |x|) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] id :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => abs_of_pos hx.1
  rw [← Measure.restrict_congr_set he, Measure.restrict_union hd measurableSet_Ioo,
    Measure.map_add _ _ (show Measurable (fun x : ℝ => |x|) by fun_prop), Measure.map_congr hm, Measure.map_congr hp,
    Measure.map_id, hneg, show (2:ℝ≥0∞) = 1 + 1 by norm_num, add_smul, one_smul]

variable {d : ℕ}

private theorem face_projection (k : Fin (d+1)) :
    (boxFace (-1) 1 k 1).map (fun x j => x (k.succAbove j)) =
      Measure.pi (fun _ : Fin d => volume.restrict (Ioo (-1:ℝ) 1)) := by
  let μ := Function.update (side (-1 : Point (d+1)) 1) k (Measure.dirac 1)
  have h := measurePreserving_piFinSuccAbove (α := fun _ => ℝ) μ k
  have hk : μ k = Measure.dirac 1 := Function.update_self _ _ _
  have hrest : (fun j => μ (k.succAbove j)) =
      (fun _ : Fin d => volume.restrict (Ioo (-1:ℝ) 1)) := by
    funext j
    exact Function.update_of_ne (k.succAbove_ne j) _ _
  rw [hk, hrest] at h
  exact (measurePreserving_snd.comp h).map_eq

/-- The exact Jacobian of the folding map, including the empty product. -/
theorem face_abs_map (k : Fin (d+1)) :
    (boxFace (-1) 1 k 1).map (fun x j => |x (k.succAbove j)|) =
      ((2:ℝ≥0∞)^d) • volume.restrict (unit d) := by
  let proj := fun (x : Pt (d+1)) (j : Fin d) => x (k.succAbove j)
  let fold := fun (x : Pt d) (j : Fin d) => |x j|
  let μ := (volume : Measure ℝ).restrict (Ioo (-1) 1)
  have hp : Measurable proj := by unfold proj; fun_prop
  have hf : Measurable fold := by unfold fold; fun_prop
  have ha : Measurable (fun x : ℝ => |x|) := by fun_prop
  change (boxFace (-1) 1 k 1).map (fold ∘ proj) = _
  rw [← Measure.map_map hf hp]
  have hproj : (boxFace (-1) 1 k 1).map proj = Measure.pi (fun _ : Fin d => μ) :=
    face_projection k
  rw [hproj]
  unfold fold
  rw [Measure.pi_map_pi (μ := fun _ : Fin d => μ)
    (f := fun _ x => |x|) (fun _ => ha.aemeasurable)]
  refine Measure.pi_eq fun s _ => ?_
  have hu : volume.restrict (unit d) =
      Measure.pi (fun _ : Fin d => volume.restrict (Ioo (0:ℝ) 1)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => Ioo 0 1)
  simp only [μ, hu, smul_apply, smul_eq_mul, Measure.pi_pi, abs_interval,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem face_avg (k : Fin (d+1)) {f : Pt d → ℝ} (hf : Measurable f) :
    faceAvg (-1) 1 k 1 (fun x => f (fun j => |x (k.succAbove j)|)) =
      ∫ u in unit d, f u := by
  have hg : Measurable (fun (x : Pt (d+1)) (j : Fin d) => |x (k.succAbove j)|) := by
    fun_prop
  have hmass := map_measureReal_apply (μ := boxFace (-1) 1 k 1) hg MeasurableSet.univ
  rw [face_abs_map, measureReal_ennreal_smul_apply, preimage_univ, measureReal_def,
    Measure.restrict_apply_univ, unit_volume, ENNReal.toReal_one, mul_one] at hmass
  have hi := integral_map (μ := boxFace (-1) 1 k 1) hg.aemeasurable hf.aestronglyMeasurable
  rw [face_abs_map, integral_smul_measure, smul_eq_mul] at hi
  rw [faceAvg, ← hi, ← hmass, ENNReal.toReal_pow]
  exact mul_div_cancel_left₀ _ (by norm_num)

end JointEntropy.Grid
end
