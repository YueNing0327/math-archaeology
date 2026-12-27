import JointEntropy.KernelDefs
import JointEntropy.KernelFront
import JointEntropy.GridMean
import JointEntropy.GridPrefix
import JointEntropy.GridBox

/-! The prefix block is a product of lower strips up to null grid walls.
The pushforward of the entire unit cube accounts for every factor of m;
no representative point of any cell replaces a physical average. -/
open MeasureTheory Set Function
open scoped ENNReal Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {f : Pt d → ℝ}

/-- Exchange the finite prefix average and the continuous integral. -/
theorem boxMean_swap (E : Set (Cell d m)) (x : Cell d m) (hf : Continuous f) :
    boxMean E (fun y => avg y f) x =
      ∫ u in unit d, boxMean E (fun y => f (point y u)) x := by
  let g (y : Cell d m) (u : Pt d) := (lineBox E x).indicator (fun z => f (point z u)) y
  have hi (y : Cell d m) : IntegrableOn (g y) (unit d) := by
    by_cases hy : y ∈ lineBox E x
    · simp only [g, indicator_of_mem hy]
      exact unit_integrable (hf.comp (show Continuous (point y) by unfold point; fun_prop))
    · simp only [g, indicator_of_notMem hy]
      exact integrableOn_zero
  unfold boxMean weightSum
  rw [integral_const_mul, integral_finsetSum _ (fun y _ => hi y)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ lineBox E x <;> simp [g, hy, avg]

private theorem scale_interval {r : ℝ} (hr : 0 < r) :
    (volume.restrict (Ioo (0:ℝ) 1)).map (fun x => x*r) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Ioo 0 r) := by
  have hpre : (fun x : ℝ => x*r) ⁻¹' Ioo 0 r = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    exact and_congr (mul_pos_iff_of_pos_right hr) (by simpa using (mul_lt_mul_iff_left₀ hr (b := x) (c := 1)))
  have hm : Measurable (fun x : ℝ => x*r) := by fun_prop
  rw [← hpre, ← Measure.restrict_map hm measurableSet_Ioo,
    Real.map_volume_mul_right hr.ne', abs_of_pos (inv_pos.mpr hr), Measure.restrict_smul]

private theorem scale_block {r : Pt d} (hr : ∀ j, 0 < r j) :
    (volume.restrict (unit d)).map (fun u j => u j * r j) =
      (∏ j, ENNReal.ofReal (r j)⁻¹) • volume.restrict (univ.pi fun j => Ioo 0 (r j)) := by
  have hu : volume.restrict (unit d) =
      Measure.pi (fun _ : Fin d => volume.restrict (Ioo (0:ℝ) 1)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => Ioo 0 1)
  have hv : volume.restrict (univ.pi (fun j => Ioo 0 (r j))) =
      Measure.pi (fun j => volume.restrict (Ioo 0 (r j))) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) _
  rw [hu, hv, Measure.pi_map_pi (f := fun j u => u*r j)
    (fun _ => (show Measurable _ by fun_prop).aemeasurable)]
  refine Measure.pi_eq fun s _ => ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, scale_interval (hr _),
    Finset.prod_mul_distrib]

/-- The domain of integration is the actual lower box modulo null walls. -/
theorem lineBox_region (E : Set (Cell d m)) (x : Cell d m) :
    region (lineBox E x) =ᵐ[volume] univ.pi (fun j => Ioo 0 (frac (line E j x))) := by
  have hc (j : Fin d) : strip (front (line E j x)) =ᵐ[volume] Ioo 0 (frac (line E j x)) := by
    simpa only [frac, front_card] using strip_lower (front_lower (line E j x))
  have hall (j : Fin d) :
      ∀ᵐ u : Pt d ∂volume, u j ∈ strip (front (line E j x)) ↔ u j ∈ Ioo 0 (frac (line E j x)) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (volume : Measure ℝ)) (i := j)).eventually (hc j)
  filter_upwards [ae_all_iff.mpr hall] with u hu
  rw [mem_region, mem_univ_pi]
  constructor
  · rintro ⟨y, hy, hyu⟩ j
    exact (hu j).mp (mem_strip.mpr ⟨y j, hy j (mem_univ _), hyu j (mem_univ _)⟩)
  · intro h
    have hsel (j : Fin d) := mem_strip.mp ((hu j).mpr (h j))
    choose y hy hseg using hsel
    exact ⟨y, fun j _ => hy j, fun j _ => hseg j⟩

theorem boxMean_integral [NeZero m] {E : Set (Cell d m)} {x : Cell d m}
    (hx : x ∈ E) (hf : Continuous f) :
    boxMean E (fun y => avg y f) x =
      ∫ u in unit d, f (fun j => u j * frac (line E j x)) := by
  let r : Pt d := fun j => frac (line E j x)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hr (j : Fin d) : 0 < r j := by
    have hne : (line E j x).Nonempty := ⟨x j, by simp [line, hx]⟩
    exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos (line E j x).toFinite).mpr hne)) hm
  have hg : Measurable (fun (u : Pt d) j => u j * r j) := by fun_prop
  have he := integral_map (μ := volume.restrict (unit d)) hg.aemeasurable hf.aestronglyMeasurable
  rw [scale_block hr, integral_smul_measure, smul_eq_mul] at he
  rw [boxMean, region_avg _ hf, setIntegral_congr_set (lineBox_region E x), ← he,
    ← mul_assoc]
  congr 1
  rw [ENNReal.toReal_prod]
  have hev (j : Fin d) : (ENNReal.ofReal (r j)⁻¹).toReal = (r j)⁻¹ :=
    ENNReal.toReal_ofReal (inv_pos.mpr (hr j)).le
  simp only [hev]
  simp only [r, frac,
    inv_div, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end JointEntropy.Grid

