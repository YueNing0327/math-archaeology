import JointEntropy.CutDefs

/-!
# Signed orthants of a cube face

No symmetry of the integrand is assumed. The positive unit cube in each
sign chart has its unscaled Lebesgue measure; the charts omit only the
coordinate hyperplanes, which have zero face measure.
-/
noncomputable section
namespace JointEntropy.Grid

open MeasureTheory Set Teichmuller
open scoped ENNReal

variable {d : ℕ}

private def withSign (e : Bool) (x : ℝ) := if e then x else -x

private lemma signed_interval (S : Set ℝ) (hS : MeasurableSet S) :
    (∑ e : Bool, (volume.restrict (Ioo (0:ℝ) 1)) (withSign e ⁻¹' S)) =
      volume.restrict (Ioo (-1:ℝ) 1) S := by
  have hneg : (volume.restrict (Ioo (0:ℝ) 1)).map Neg.neg =
      volume.restrict (Ioo (-1:ℝ) 0) := by
    have hpre : Neg.neg ⁻¹' Ioo (-1:ℝ) 0 = Ioo (0:ℝ) 1 := by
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
  rw [Fintype.sum_bool, ← Measure.restrict_congr_set he,
    Measure.restrict_union hd measurableSet_Ioo, add_apply, ← hneg,
    Measure.map_apply measurable_neg hS, add_comm]
  rfl

private lemma lift_measurable (k : Fin (d+1)) (e : Sign d) :
    Measurable (liftPt k e) := by
  apply Measurable.of_eval
  rw [k.forall_iff_succAbove]
  constructor
  · simp only [liftPt, Fin.insertNth_apply_same]
    exact measurable_const
  · intro j
    simp only [liftPt, Fin.insertNth_apply_succAbove, reflectPt]
    cases e j <;> simp <;> fun_prop

private lemma signed_rectangle (k : Fin (d+1)) (e : Sign d)
    (S : Fin (d+1) → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    ((volume.restrict (unit d)).map (liftPt k e)) (univ.pi S) =
      (Measure.dirac (1:ℝ)) (S k) *
        ∏ j, volume.restrict (Ioo (0:ℝ) 1) (withSign (e j) ⁻¹' S (k.succAbove j)) := by
  rw [Measure.map_apply (lift_measurable k e) (MeasurableSet.univ_pi hS),
    Measure.dirac_apply]
  by_cases hk : 1 ∈ S k
  · have hpre : liftPt k e ⁻¹' univ.pi S =
        univ.pi (fun j => withSign (e j) ⁻¹' S (k.succAbove j)) := by
      ext y
      simp only [mem_preimage, mem_univ_pi]
      rw [k.forall_iff_succAbove]
      simp only [liftPt, Fin.insertNth_apply_same, hk, true_and, Fin.insertNth_apply_succAbove]
      rfl
    have hu : volume.restrict (unit d) =
        Measure.pi (fun _ : Fin d => volume.restrict (Ioo (0:ℝ) 1)) :=
      Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => Ioo 0 1)
    rw [hpre, hu, Measure.pi_pi, indicator_of_mem hk, Pi.one_apply, one_mul]
  · have hpre : liftPt k e ⁻¹' univ.pi S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => hk ?_
      simpa only [liftPt, Fin.insertNth_apply_same] using (mem_univ_pi.mp hy k)
    rw [hpre, measure_empty, indicator_of_notMem hk, zero_mul]

/-- Signed charts exhaust the face up to null sets, with multiplicity one.
On rectangles this is the finite product of the two-sign interval identity. -/
theorem sign_measure (k : Fin (d+1)) :
    boxFace (-1) 1 k 1 = ∑ e : Sign d, (volume.restrict (unit d)).map (liftPt k e) := by
  unfold boxFace
  refine Measure.pi_eq fun S hS => ?_
  rw [sum_apply, Fin.prod_univ_succAbove _ k]
  simp_rw [signed_rectangle k _ S hS]
  rw [← Finset.mul_sum, Function.update_self]
  let F (j : Fin d) (e : Bool) :=
    volume.restrict (Ioo (0:ℝ) 1) (withSign e ⁻¹' S (k.succAbove j))
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Bool) F]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Function.update_of_ne (k.succAbove_ne j)]
  exact signed_interval _ (hS _)

theorem sign_integrable (k : Fin (d+1)) {f : Pt (d+1) → ℝ}
    (hf : Integrable f (boxFace (-1) 1 k 1)) (e : Sign d) :
    IntegrableOn (fun y => f (liftPt k e y)) (unit d) := by
  rw [sign_measure] at hf
  exact (integrable_finsetSum_measure.mp hf e (Finset.mem_univ e)).comp_measurable
    (lift_measurable k e)

theorem sign_sum (k : Fin (d+1)) {f : Pt (d+1) → ℝ}
    (hf : Integrable f (boxFace (-1) 1 k 1)) :
    (∫ x, f x ∂boxFace (-1) 1 k 1) = ∑ e : Sign d, ∫ y in unit d, f (liftPt k e y) := by
  rw [sign_measure] at hf ⊢
  have hi := integrable_finsetSum_measure.mp hf
  rw [integral_finsetSum_measure hi]
  refine Finset.sum_congr rfl fun e he => ?_
  exact integral_map (lift_measurable k e).aemeasurable (hi e he).aestronglyMeasurable

end JointEntropy.Grid
end
