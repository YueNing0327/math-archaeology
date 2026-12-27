import JointEntropy.SiteLocalDefs

noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Site
open Ramp JointEntropy.Cross

variable {d m : ℕ} {p t : ℝ}

/-- Physical coordinate for the angular integral. -/
private theorem kernel_physical (p : ℝ) (I : Set ℝ) (hI : MeasurableSet I) (ht : 0 < t) :
    t * angle p (dilation t⁻¹ I) =
      ∫ x in Ioo 0 t \ I, ω p (volume.real (I ∩ Ioo x t) / t) := by
  have hd : dilation t (Ioo 0 1 \ dilation t⁻¹ I) = Ioo 0 t \ I := by
    ext x
    simp only [dilation, mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, div_pos_iff_of_pos_right ht,
      div_lt_one ht, div_inv_eq_mul, div_mul_cancel₀ _ ht.ne']
  rw [angle, ← integral_resize ht, hd]
  refine setIntegral_congr_fun (measurableSet_Ioo.diff hI) fun x _ => ?_
  have he : dilation t⁻¹ I ∩ Ioo (x/t) 1 = dilation t⁻¹ (I ∩ Ioo x t) := by
    ext y
    simp only [dilation, mem_inter_iff, mem_ofPred_eq, mem_Ioo, div_inv_eq_mul,
      div_lt_iff₀ ht]
    exact and_congr_right fun _ => and_congr_right fun _ => by
      simpa using (show y*t < 1*t ↔ y < 1 from mul_lt_mul_iff_left₀ ht).symm
  rw [tailLen, he, dilate_volume (inv_pos.mpr ht), div_eq_inv_mul]

theorem scaled_cut (p : ℝ) (A : Set (Fin m)) (ht : 0 < t) :
    scaled p A t = t * angle p (dilation t⁻¹ (cut A t)) := by
  have hd : Ioo 0 t \ cut A t = Ioo 0 t \ strip A := by unfold cut; grind
  rw [scaled, kernel_physical p _ (strip_measurable A) ht,
    kernel_physical p _ (cut_measurable A t) ht, hd]
  refine setIntegral_congr_fun (measurableSet_Ioo.diff (strip_measurable A)) fun x hx => ?_
  have h : cut A t ∩ Ioo x t = strip A ∩ Ioo x t := by
    rw [cut, inter_assoc, inter_eq_self_of_subset_right (Ioo_subset_Ioo_left hx.1.1.le)]
  rw [h]

private def density (p : ℝ) (A : Set (Fin m)) (t x : ℝ) :=
  ω p ((len A t - len A (min x t)) / t)

private theorem density_zero (p : ℝ) (A : Set (Fin m)) {x : ℝ} (hx : t ≤ x ∨ 1 ≤ x) :
    density p A t x = 0 := by
  rcases le_or_gt t x with h|h
  · simp [density, min_eq_right h, ω]
  have h₁ : 1 ≤ x := hx.resolve_left h.not_ge
  replace h := h.le
  have he (y : ℝ) (hy : 1 ≤ y) : cut A y = strip A :=
    inter_eq_self_of_subset_left ((strip_sub A).trans (Ioo_subset_Ioo_right hy))
  simp [density, min_eq_left h, len, he t (h₁.trans h), he x h₁, ω]

/-- The domain of integration is independent of the cutoff, including at zero. -/
private theorem scaled_eq (p : ℝ) (A : Set (Fin m)) (ht : 0 ≤ t) :
    scaled p A t = ∫ x in Ioo 0 1 \ strip A, density p A t x := by
  rcases ht.eq_or_lt with he|h
  · subst t; simp [scaled, density, ω]
  have h' (s : ℝ) : MeasurableSet (Ioo 0 s \ strip A) :=
    measurableSet_Ioo.diff (strip_measurable A)
  rw [scaled, kernel_physical p _ (strip_measurable A) h]
  trans ∫ x in Ioo 0 t \ strip A, density p A t x
  · refine setIntegral_congr_fun (h' t) fun x hx => ?_
    have hsub : cut A x ⊆ cut A t :=
      inter_subset_inter (Subset.refl _) (Ioo_subset_Ioo_right hx.1.2.le)
    have he : strip A ∩ Ioo x t = cut A t \ cut A x := by
      ext y
      simp only [cut, Set.mem_sdiff, mem_inter_iff, mem_Ioo]
      have h₀ := hx.1.1
      have hn := hx.2
      grind
    rw [density, min_eq_left hx.1.2.le, he,
      measureReal_sdiff hsub (cut_measurable A x)
        (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)]
    rfl
  rw [← integral_indicator (h' t), ← integral_indicator (h' 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : t ≤ x ∨ 1 ≤ x
  · simp [indicator_apply, density_zero p A hx]
  · push Not at hx
    simp [indicator_apply, hx.1, hx.2]

private theorem density_mem (hp : 1 < p) (A : Set (Fin m)) (ht : 0 ≤ t) (x : ℝ) :
    density p A t x ∈ Icc 0 1 := by
  have hp₀ : 0 < p := by linarith
  have hu : (len A t - len A (min x t))/t ∈ Icc 0 1 := by
    rcases ht.eq_or_lt with h|h
    · subst t; simp
    exact ⟨div_nonneg (sub_nonneg.mpr (len_mono A (min_le_right x t))) ht,
      (div_le_one h).mpr ((sub_le_self _ (show 0 ≤ len A (min x t)
        from measureReal_nonneg)).trans (len_bounds A ht).2)⟩
  have hg : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp.le)
  have hv := sub_nonneg.mpr hu.2
  exact ⟨mul_nonneg hg (sub_nonneg.mpr (Real.rpow_le_one hv (sub_le_self _ hu.1) hp₀.le)),
    (mul_le_of_le_one_right hg (sub_le_self _ (Real.rpow_nonneg hv p))).trans
      (sub_le_self _ (by positivity))⟩

theorem scaled_nonneg (hp : 1 < p) (A : Set (Fin m)) (ht : 0 ≤ t) :
    0 ≤ scaled p A t := by
  rw [scaled_eq p A ht]
  exact integral_nonneg fun x => (density_mem hp A ht x).1

private theorem omega_cont (hp : 1 < p) : Continuous (ω p) := by
  have hp₀ : 0 ≤ p := by linarith
  unfold ω
  exact continuous_const.mul (continuous_const.sub
    ((continuous_const.sub continuous_id').rpow_const fun _ => Or.inr hp₀))

private theorem density_cont (hp : 1 < p) (A : Set (Fin m)) {x : ℝ} (hx : 0 < x) :
    Continuous (fun t => density p A t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := (0:ℝ)))
    filter_upwards [gt_mem_nhds hx] with u hu
    exact density_zero p A (Or.inl hu.le)
  have hn := (len_continuous A).sub
    ((len_continuous A).comp ((continuous_const (y := x)).min continuous_id'))
  exact (omega_cont hp).continuousAt.comp (hn.continuousAt.div (continuousAt_id' t) ht)

theorem scaled_cont (hp : 1 < p) (A : Set (Fin m)) : ContinuousOn (scaled p A) (Ici 0) := by
  have hmeas := measurableSet_Ioo (a := (0:ℝ)) (b := 1) |>.diff (strip_measurable A)
  refine ContinuousOn.congr (f := fun t => ∫ x in Ioo 0 1 \ strip A, density p A t x)
    ?_ (fun t ht => scaled_eq p A ht)
  refine continuousOn_of_dominated (F := density p A) (bound := fun _ => 1) ?_ ?_ ?_ ?_
  · intro t _
    have h : Continuous (density p A t) :=
      (omega_cont hp).comp ((continuous_const.sub
        ((len_continuous A).comp (continuous_id'.min continuous_const))).div_const t)
    exact h.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun x => ?_
    have h := density_mem hp A ht x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · exact integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  · filter_upwards [ae_restrict_mem hmeas] with x hx
    exact (density_cont hp A hx.1.1).continuousOn

private def clamped (p : ℝ) (A : Set (Fin m)) (t : ℝ) := scaled p A (max t 0)

private theorem clamped_cont (hp : 1 < p) (A : Set (Fin m)) :
    Continuous (clamped p A) :=
  (scaled_cont hp A).comp_continuous (continuous_id'.max continuous_const) fun y => le_max_right y (0:ℝ)

private theorem tax_eq (p : ℝ) (f : Fibres d m) (k : Fin d) (x : Cell d m) :
    tax p f k x = fun t => ∑ j, ∫ u in span j t, clamped p (line (sectionAt f j) k x) u := by
  funext t
  refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun (span_measurable j t) fun u hu => ?_
  rw [clamped, max_eq_left hu.2.1.le]

theorem tax_nonneg (hp : 1 < p) (f : Fibres d m) (k : Fin d) (x : Cell d m) (t : ℝ) :
    0 ≤ tax p f k x t := by
  refine Finset.sum_nonneg fun j _ => setIntegral_nonneg (span_measurable j t) fun u hu => ?_
  exact scaled_nonneg hp _ hu.2.1.le

theorem tax_zero (p : ℝ) (f : Fibres d m) (k : Fin d) (x : Cell d m) : tax p f k x 0 = 0 := by
  simp [tax, span]

private theorem span_cont (j : Fin m) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t => ∫ u in span j t, g u) := by
  have hi : Integrable ((segment j).indicator g) :=
    (hg.integrableOn_Icc.mono_set ((segment_sub j).trans Ioo_subset_Icc_self)).integrable_indicator
      (segment_measurable j)
  have hc := intervalIntegral.continuous_primitive
    (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0
  refine hc.congr fun t => ?_
  unfold span
  rcases le_total 0 t with ht|ht
  · rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator (segment_measurable j), inter_comm]
  · have he : Ioo t 0 ∩ segment j = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      exact hy.1.2.not_ge (segment_sub j hy.2).1.le
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, setIntegral_indicator (segment_measurable j), he,
      Ioo_eq_empty_of_le ht, inter_empty, setIntegral_empty, neg_zero]

theorem tax_cont (hp : 1 < p) (f : Fibres d m) (k : Fin d) (x : Cell d m) :
    Continuous (tax p f k x) := by
  rw [tax_eq]
  exact continuous_finsetSum _ fun j _ => span_cont j (clamped_cont hp _)

theorem tax_deriv (hp : 1 < p) (f : Fibres d m) (k : Fin d) (x : Cell d m) {i : Fin m}
    (h : t ∈ segment i) :
    HasDerivAt (tax p f k x) (scaled p (line (sectionAt f i) k x) t) t := by
  rw [tax_eq]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    span_integral_deriv j h (clamped_cont hp (line (sectionAt f j) k x))
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, clamped,
    max_eq_left (segment_sub i h).1.le] using hd

end JointEntropy.Grid.Site
end

