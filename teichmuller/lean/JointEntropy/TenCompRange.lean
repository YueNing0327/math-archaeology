import JointEntropy.TenCompPhi
import JointEntropy.CompAxis
import JointEntropy.CompDelta
import JointEntropy.CompMotion
import JointEntropy.MidSheetIntegral

/-! Refund estimates in dimension ten, including zero-length sections and
arbitrarily small positive lengths. The only geometry needed is that of
the common displacement function and the area-preserving row move. -/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp

variable {l d a t : ℝ}

/-- A simultaneous change of length and fee has the certified marginal
cost `edge`. The derivative is taken only at a nonempty section. -/
theorem refund_deriv (hl : 0 < l+t) (hr : ratio l d a t ∈ Icc 0 (Real.log 2)) :
    HasDerivAt (fun x => refund (l+x) (d+a*x)) (edge a (ratio l d a t)) t := by
  have h := ((hasDerivAt_id' t).const_add l).mul
    ((phi_deriv hr).comp t (JointEntropy.Comp.ratio_deriv hl))
  convert h using 1
  · rfl
  · simp only [edge, Function.comp_apply]
    field_simp

theorem refund_change (hl : 0 ≤ l) (h0 : Valid l d) (ha : Step a)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+a*t)) :
    (upper-midIn)*t ≤ refund (l+t) (d+a*t) - refund l d ∧
      refund (l+t) (d+a*t) - refund l d ≤ upper*t := by
  rcases ht.eq_or_lt with h | ht
  · simp [← h]
  rcases hl.eq_or_lt with h | hl
  · subst l
    have hd : d = 0 := le_antisymm (by simpa using h0.2) h0.1
    subst d
    have hu := hv.ratio (by simpa)
    rw [zero_add, zero_add, mul_div_cancel_right₀ _ ht.ne'] at hu
    obtain ⟨hlo, hhi⟩ := edge_bounds hu ha
    simp only [edge, sub_self, zero_mul, add_zero] at hlo hhi
    simp only [refund, zero_add, mul_div_cancel_right₀ _ ht.ne', zero_mul, sub_zero]
    rw [mul_comm t]
    exact ⟨mul_le_mul_of_nonneg_right hlo ht.le, mul_le_mul_of_nonneg_right hhi ht.le⟩
  have hpath (s : ℝ) (hs : s ∈ Icc 0 t) : ratio l d a s ∈ Icc (0:ℝ) (Real.log 2) :=
    (h0.mix hv hs).ratio (add_pos_of_pos_of_nonneg hl hs.1)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :=
    refund_deriv (add_pos_of_pos_of_nonneg hl hs.1) (hpath s hs)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => refund (l+x) (d+a*x)) (fun x => edge a (ratio l d a x)) ht
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hb := edge_bounds (hpath s (Ioo_subset_Icc_self hs)) ha
  simp only [mul_zero, add_zero, sub_zero] at he
  rw [he] at hb
  exact ⟨(le_div_iff₀ ht).mp hb.1, (div_le_iff₀ ht).mp hb.2⟩

variable {A B : Set ℝ}

theorem cost_inclusion (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfb : volume B ≠ ⊤) (hab : A ⊆ B) :
    (upper-midIn)*(volume.real B - volume.real A) ≤ cost B - cost A ∧
      cost B - cost A ≤ upper*(volume.real B - volume.real A) := by
  obtain ⟨a, ha, he⟩ := JointEntropy.Comp.delta_step hA hB hfb hab
  have hv : Valid (volume.real A + (volume.real B - volume.real A))
      (delta A + a*(volume.real B - volume.real A)) := by
    rw [← he, add_sub_cancel]
    exact JointEntropy.Comp.delta_valid hB hfb
  have h := refund_change measureReal_nonneg
    (JointEntropy.Comp.delta_valid hA (measure_ne_top_of_subset hab hfb)) ha
    (sub_nonneg.mpr (measureReal_mono hab hfb)) hv
  rw [← he, add_sub_cancel] at h
  exact h

/-- An arbitrary pair first grows to its union from each side. The
common linear part cancels at equal area; only the deleted set is taxed. -/
theorem cost_change (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfa : volume A ≠ ⊤) (hfb : volume B ≠ ⊤) :
    cost B - cost A ≤ upper*(volume.real B-volume.real A) +
      midIn * volume.real (A \ B) := by
  have hu := hA.union hB
  have hf : volume (A ∪ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfa, hfb⟩) (measure_union_le _ _)
  have hlo := (cost_inclusion hB hu hf subset_union_right).1
  have hhi := (cost_inclusion hA hu hf subset_union_left).2
  rw [measureReal_sdiff' hB hfa hfb]
  linarith only [hlo, hhi]

open Filter
open scoped Topology

theorem refund_limit {l d : ℕ → ℝ} {L D : ℝ}
    (hl : Tendsto l atTop (𝓝 L)) (hd : Tendsto d atTop (𝓝 D))
    (hn : ∀ n, 0 ≤ l n) (hv : ∀ n, Valid (l n) (d n)) :
    Tendsto (fun n => refund (l n) (d n)) atTop (𝓝 (refund L D)) := by
  rcases eq_or_ne L 0 with hL | hL
  · subst L
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.log 2)).exists_bound_of_continuousOn
      phi_continuous.continuousOn
    have hratio (n : ℕ) : d n / l n ∈ Icc 0 (Real.log 2) := by
      refine ⟨div_nonneg (hv n).1 (hn n), ?_⟩
      rcases (hn n).eq_or_lt with h | h
      · rw [← h, div_zero]
        exact Real.log_nonneg (by norm_num)
      · exact (div_le_iff₀ h).mpr (hv n).2
    have hb (n : ℕ) : |refund (l n) (d n)| ≤ l n * C := by
      rw [refund, abs_mul, abs_of_nonneg (hn n)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC _ (hratio n)) (hn n)
    have hu := hl.mul_const C
    rw [zero_mul] at hu
    have hd' := hu.neg
    rw [neg_zero] at hd'
    rw [show refund 0 D = 0 by simp [refund]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' hu
      (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)
  · exact hl.mul (phi_continuous.continuousAt.tendsto.comp (hd.div hl hL))

open Function in
theorem cost_integrable_area {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Integrable (fun x => cost (transverse U I x)) volume := by
  let A := transverse U I
  let l (x : ℝ) := volume.real (A x)
  have hl : Measurable l := by
    unfold l A
    simp_rw [transverse_length hI]
    exact (rows_measurable hI).stronglyMeasurable.integral_prod_left.measurable
  have hd : Measurable (fun x => delta (A x)) :=
    measurable_const.mul (transverse_height_data_at (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173)
      hU hS hUs ⟨R, hR⟩ hs hI).1
  have hm : Measurable (fun x => cost (A x)) :=
    hl.mul (phi_continuous.measurable.comp (hd.div hl))
  have hsupport : support (fun x => cost (A x)) ⊆ Ioo 0 R := by
    intro x hx
    by_contra h
    have hzero : A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => h (hs y hy.2)
    exact hx (by simp [hzero, cost, refund])
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    phi_continuous.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset hsupport).mp
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards with x
  have hA : MeasurableSet (A x) := hU.inter (measurable_prodMk_right hI)
  have hf : volume (A x) ≠ ⊤ := measure_ne_top_of_subset
    (show A x ⊆ Ioo 0 S from fun _ hy => hUs hy.1) measure_Ioo_lt_top.ne
  have hv := JointEntropy.Comp.delta_valid hA hf
  have h01 : l x ∈ Icc (0:ℝ) 1 := by
    unfold l A
    rw [transverse_length hI]
    exact occ_mem_all (fun y t => rowIndicator_mem (I y) t) x
  have hr : delta (A x) / l x ∈ Icc (0:ℝ) (Real.log 2) := by
    rcases h01.1.eq_or_lt with h | h
    · simp only [← h, div_zero]
      exact ⟨le_rfl, Real.log_nonneg (by norm_num)⟩
    · exact ⟨div_nonneg hv.1 h.le, (div_le_iff₀ h).mpr hv.2⟩
  change ‖l x * phi (delta (A x) / l x)‖ ≤ C
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h01.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h01.2).trans (hC _ hr)

variable {R S : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

theorem cost_refund_precise (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∫ x, cost (transverse U (bottomRows I) x)) - (∫ x, cost (transverse U I x)) ≤
      1.355 * (∫ y in U, height 0.173 (I y)) := by
  let A := transverse U I
  let B := transverse U (bottomRows I)
  have hA (x : ℝ) : MeasurableSet (A x) := hU.inter (measurable_prodMk_right hI)
  have hB (x : ℝ) : MeasurableSet (B x) := hU.inter (measurable_prodMk_right (bottom_graph hI))
  have hfa (x : ℝ) : volume (A x) ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hUs hy.1) measure_Ioo_lt_top.ne
  have hfb (x : ℝ) : volume (B x) ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hUs hy.1) measure_Ioo_lt_top.ne
  obtain ⟨ha,hb,hc,he,hm⟩ := JointEntropy.Comp.motion hU hR hs hI
  have h₁ := cost_integrable_area hU hS hUs hR hs hI
  have h₂ := cost_integrable_area hU hS hUs hR (bottom_bounded hR hs) (bottom_graph hI)
  have hle := integral_mono (h₂.sub h₁) (((hb.sub ha).const_mul upper).add (hc.const_mul midIn))
    (fun x => cost_change (hA x) (hB x) (hfa x) (hfb x))
  erw [integral_sub h₂ h₁, integral_add ((hb.sub ha).const_mul upper) (hc.const_mul midIn),
    integral_const_mul, integral_const_mul, integral_sub hb ha, he, sub_self, mul_zero, zero_add] at hle
  exact hle.trans (mid_removed_bound_precise (integral_nonneg fun _ =>
    (height_at_bounds (by norm_num) _).1) hm)

theorem cost_refund (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    (∫ x, cost (transverse U (bottomRows I) x)) - (∫ x, cost (transverse U I x)) ≤
      1.38 * (∫ y in U, height 0.173 (I y)) := by
  exact (cost_refund_precise hU hS hUs hR hs hI).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun _ =>
      (height_at_bounds (by norm_num) _).1))

end JointEntropy.Ten.Comp
