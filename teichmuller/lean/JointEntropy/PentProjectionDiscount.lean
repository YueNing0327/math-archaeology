import JointEntropy.PentProjectionKernel

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


private theorem cost_mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {I : Set ℝ} (hI : MeasurableSet I)
    (u : ℝ) : cost s I u ∈ Icc 0 (min s (tailLen I u)) := by
  have hm := hI.inter (measurableSet_Ioo (a := u) (b := 1))
  have hn (y : ℝ) (hy : y ∈ I ∩ Ioo u 1) : 0 ≤ min 1 (s/(1-y)) :=
    le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le))
  refine ⟨le_min hs.1.le (setIntegral_nonneg hm hn),min_le_min le_rfl ?_⟩
  have hi : IntegrableOn (fun _ => (1:ℝ)) (I ∩ Ioo u 1) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  have h := integral_mono_of_nonneg (ae_restrict_of_forall_mem hm hn) hi.integrable
    (ae_restrict_of_forall_mem hm fun _ _ => min_le_left _ _)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,tailLen] using h

private theorem inner_nonneg (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) (u : ℝ) :
    0 ≤ ∫ s in Ioo (0:ℝ) 1, cost s I u * density p s :=
  setIntegral_nonneg measurableSet_Ioo fun _ hs =>
    mul_nonneg (cost_mem hs hI u).1 (density_nonneg hp hs)

theorem angle_nonneg (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) :
    0 ≤ angle p I := setIntegral_nonneg (measurableSet_Ioo.diff hI) fun u _ => inner_nonneg hp hI u

theorem angle_le (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) :
    angle p I ≤ Cross.angle p I := by
  have ht : Antitone (tailLen I) := fun _ _ h =>
    measureReal_mono (inter_subset_inter Subset.rfl (Ioo_subset_Ioo_left h))
      (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  have hv (w : ℝ) (hw : w ∈ Ioo (0:ℝ) 1) : tailLen I w ∈ Icc (0:ℝ) 1 := by
    refine ⟨measureReal_nonneg, (ht hw.1.le).trans ?_⟩
    exact (measureReal_mono (μ := volume)
      (show I ∩ Ioo (0:ℝ) 1 ⊆ Ioo 0 1 from inter_subset_right)
      measure_Ioo_lt_top.ne).trans_eq (by rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero])
  have hi : IntegrableOn (fun w => ω p (tailLen I w)) (Ioo 0 1 \ I) := by
    have hm : Measurable (fun w => ω p (tailLen I w)) := by
      have h := ht.measurable
      unfold ω
      fun_prop
    refine IntegrableOn.of_bound (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne).lt_top
      hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff hI)] with w hw
    obtain ⟨hn,hg⟩ := hv w hw.1
    have hp0 := zero_lt_one.trans hp
    have hh := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
    have hx := sub_nonneg.mpr hg
    rw [ω,Real.norm_of_nonneg (mul_nonneg hh (sub_nonneg.mpr
      (Real.rpow_le_one hx (sub_le_self _ hn) hp0.le)))]
    exact (mul_le_of_le_one_right hh (sub_le_self _ (Real.rpow_nonneg hx _))).trans
      (sub_le_self _ (by positivity))
  unfold angle Cross.angle
  refine integral_mono_of_nonneg (.of_forall fun u => inner_nonneg hp hI u) hi.integrable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff hI)] with u hu
  rw [← integral_cap hp (hv u hu.1)]
  refine integral_mono_of_nonneg ?_ (integrable_cap hp _).integrable ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (cost_mem hs hI u).1 (density_nonneg hp hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_le_mul_of_nonneg_right (cost_mem hs hI u).2 (density_nonneg hp hs)

theorem scaled_nonneg (hp : 1 < p) (A : Set (Fin m)) (hx : 0 ≤ x) :
    0 ≤ scaled p A x := mul_nonneg hx (angle_nonneg hp (stretch_meas x A))

theorem scaled_le (hp : 1 < p) (A : Set (Fin m)) (hx : 0 ≤ x) :
    scaled p A x ≤ Site.scaled p A x :=
  mul_le_mul_of_nonneg_left (angle_le hp (stretch_meas x A)) hx

variable {d : ℕ}

theorem angular_nonneg (hp : 1 < p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (l : Fin d) :
    0 ≤ angular p A i l := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ =>
    setIntegral_nonneg (Ramp.span_measurable j 1) fun _ hu => ?_
  exact scaled_nonneg hp _ hu.2.1.le

theorem angular_le (hp : 1 < p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (l : Fin d) :
    angular p A i l ≤ Site.angular p A i l := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
  have hi (B : Set (Fin m)) : IntegrableOn (Site.scaled p B) (Ramp.span j 1) :=
    ((Site.scaled_cont hp B).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      (inter_subset_right.trans Ioo_subset_Icc_self)
  exact integral_mono_of_nonneg (ae_restrict_of_forall_mem (Ramp.span_measurable j 1)
    fun _ hu => scaled_nonneg hp _ hu.2.1.le) (hi _).integrable
    (ae_restrict_of_forall_mem (Ramp.span_measurable j 1) fun _ hu => scaled_le hp _ hu.2.1.le)

theorem cyclic [NeZero d] [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell (d+1) m))
    {i j k : Fin (d+1)} {l r s : Fin d}
    (hl : i.succAbove l = j) (hr : j.succAbove r = k) (hs : k.succAbove s = i) :
    3*V A + 1.032*(angular p A i l + angular p A j r + angular p A k s) ≤
      PentTriangle.wall A i l + PentTriangle.wall A j r + PentTriangle.wall A k s := by
  refine le_trans ?_ (PentTriangle.cyclic hp A hl hr hs)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (angular_le hp.1 _ _ _) (angular_le hp.1 _ _ _)) (angular_le hp.1 _ _ _)) (by norm_num))

end JointEntropy.Grid.PentProjection
