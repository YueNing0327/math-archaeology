import JointEntropy.PentProjectionDiscount

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


variable {Y : Type*} [MeasurableSpace Y]

private theorem variableIntegral {f : Y → ℝ → ℝ} {I : Y → Set ℝ}
    (hf : Measurable (Function.uncurry f)) (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => ∫ y in I x, f x y) := by
  classical
  have hm : Measurable (Function.uncurry (fun x => (I x).indicator (f x))) := by
    convert hf.indicator hI using 1
    ext z
    simp only [Function.uncurry,indicator_apply,mem_ofPred_eq]
  have hi (x : Y) : MeasurableSet (I x) :=
    (measurable_const (a := x) |>.prodMk measurable_id) hI
  simpa only [integral_indicator (hi _)] using
    (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem cost_measurable {s u : Y → ℝ} {I : Y → Set ℝ}
    (hs : Measurable s) (hu : Measurable u) (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => cost (s x) (I x) (u x)) := by
  refine hs.min (variableIntegral (f := fun x y => min 1 (s x/(1-y))) ?_ ?_)
  · unfold Function.uncurry
    fun_prop
  · exact hI.inter ((measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

theorem angle_measurable (p : ℝ) {I : Y → Set ℝ}
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) : Measurable (fun x => angle p (I x)) := by
  refine variableIntegral ?_ ((measurable_snd measurableSet_Ioo).diff hI)
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  refine Measurable.stronglyMeasurable (Measurable.mul
    (cost_measurable (I := fun z : (Y × ℝ) × ℝ => I z.1.1) measurable_snd measurable_fst.snd
      ((measurable_fst.fst.fst.prodMk measurable_snd) hI)) ?_)
  change Measurable (fun a : (Y × ℝ) × ℝ => density p a.2)
  unfold density
  fun_prop

theorem scaled_measurable (p : ℝ) (A : Set (Fin m)) : Measurable (scaled p A) :=
  measurable_id'.mul (angle_measurable p (I := fun x => stretch x A)
    ((measurable_snd.div measurable_fst.inv) (strip_measurable A)))

theorem scaled_int (hp : 1 < p) (A : Set (Fin m)) : IntegrableOn (scaled p A) (Icc 0 1) := by
  refine ((Site.scaled_cont hp A).mono Icc_subset_Ici_self).integrableOn_Icc.mono'
    (scaled_measurable p A).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (scaled_nonneg hp A hx.1)]
  exact scaled_le hp A hx.1

end JointEntropy.Grid.PentProjection
