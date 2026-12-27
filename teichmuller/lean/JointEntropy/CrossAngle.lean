import JointEntropy.CrossLineDefs

/-! min-coordinate.md (2). Only the part of the track below 1 enters
the angular fee. All integrals are in the original slice coordinate. -/
open Set MeasureTheory
namespace JointEntropy.Cross

variable {I : Set ℝ} {p v w z c : ℝ}

theorem tailLen_anti (h : Track I) : Antitone (tailLen I) := by
  intro x y hxy
  exact measureReal_mono (inter_subset_inter (Subset.rfl) (Ioo_subset_Ioo_left hxy))
    (measure_ne_top_of_subset inter_subset_left h.finite)

theorem tailLen_mem (h : Track I) (hw : 0 ≤ w) : tailLen I w ∈ Icc (0:ℝ) 1 := by
  refine ⟨measureReal_nonneg, (tailLen_anti h hw).trans ?_⟩
  exact (measureReal_mono (μ := volume)
    (show I ∩ Ioo (0:ℝ) 1 ⊆ Ioo 0 1 from inter_subset_right)
    measure_Ioo_lt_top.ne).trans_eq (by rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero])

theorem omega_mem (hp : p ∈ Ioc (1:ℝ) P) (hv : v ∈ Icc (0:ℝ) 1) :
    ω p v ∈ Icc 0 γ := by
  have hp0 := zero_lt_one.trans hp.1
  refine ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.1.le))
    (sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hv.2) (sub_le_self _ hv.1) hp0.le)),
    (omega_le hp hv).trans ?_⟩
  rw [ω, show 1-1/P = γ by norm_num [P,γ]]
  exact mul_le_of_le_one_right (by norm_num [γ])
    (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _))

theorem angle_int (h : Track I) (hp : p ∈ Ioc (1:ℝ) P) :
    IntegrableOn (fun w => ω p (tailLen I w)) (Ioo 0 1) := by
  have hm : Measurable (fun w => ω p (tailLen I w)) :=
    by
      have ht := (tailLen_anti h).measurable
      unfold ω
      fun_prop
  refine IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable γ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  obtain ⟨hn,hg⟩ := omega_mem hp (tailLen_mem h hy.1.le)
  rw [Real.norm_of_nonneg hn]
  exact hg

theorem angle_cut (h : Track I) (hp : p ∈ Ioc (1:ℝ) P)
    (hz : z ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc z 1) :
    angle p I = (∫ w in Ioo 0 z \ I, ω p (tailLen I w)) +
      (∫ w in Ioo z c \ I, ω p (tailLen I w)) +
      (∫ w in Ioo c 1 \ I, ω p (tailLen I w)) := by
  let f := Iᶜ.indicator (fun w => ω p (tailLen I w))
  have hf : IntegrableOn f (Ioo 0 1) := (angle_int h hp).indicator h.meas.compl
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hf.mono_set (Ioo_subset_Ioo ha hb))
  have he {a b : ℝ} (hab : a ≤ b) :
      (∫ w in Ioo a b \ I, ω p (tailLen I w)) = ∫ w in a..b, f w := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_indicator h.meas.compl).symm
  have hc₀ := hz.1.trans hc.1
  rw [angle, he zero_le_one, he hz.1, he hc.1, he hc.2,
    intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hz.1 hz.2) (hi hz.1 hc.1 hc.2),
    intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hc₀ hc.2) (hi hc₀ hc.2 le_rfl)]

theorem angle_cap (h : Track I) (hp : p ∈ Ioc (1:ℝ) P) :
    angle p I ≤ 0.71 ∧ angle p I ≤ holes I 1 := by
  let S := Ioo (0:ℝ) 1 \ I
  have hv := tailLen_mem h (w := 0) le_rfl
  have hS : volume.real S = 1-tailLen I 0 := by
    unfold S tailLen
    rw [← sdiff_inter_self_eq_sdiff, measureReal_sdiff inter_subset_right
      (h.meas.inter measurableSet_Ioo) measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
  have he : angle p I ≤ volume.real S * ω P (tailLen I 0) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on ((angle_int h hp).mono_set sdiff_subset)
      (integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne))
      (measurableSet_Ioo.diff h.meas) ?_
    intro y hy
    have hm := tailLen_mem h hy.1.1.le
    exact (omega_le hp hm).trans (omega_mono hm.1 (tailLen_anti h hy.1.1.le) hv.2)
  constructor
  · rw [hS] at he
    exact he.trans (omega_full hv)
  · have hγ := (omega_mem (show P ∈ Ioc (1:ℝ) P from ⟨by norm_num [P],le_rfl⟩) hv).2
    exact he.trans (mul_le_of_le_one_right measureReal_nonneg (hγ.trans (by norm_num [γ])))

end JointEntropy.Cross
