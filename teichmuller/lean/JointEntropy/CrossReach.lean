import JointEntropy.CrossLineDefs
import JointEntropy.CrossAngle

/-! min-coordinate §4, first two pieces of (9). The angular charge
before z only sees the line length. Between z and c the remaining
charge after rescue can be shifted to the right endpoint. -/

open Set MeasureTheory
namespace JointEntropy.Cross

variable {I : Set ℝ} {b p z c : ℝ}

theorem reach_mass (h : Track I) (hz : 0 ≤ z) (hc : z ≤ c) :
    volume.real (I ∩ Ioo 0 z) + volume.real (I ∩ Ioo z c) = volume.real (I ∩ Ioo 0 c) := by
  have e (x y : ℝ) : volume.real (I ∩ Ioo x y) = volume.real (I ∩ Ioc x y) :=
    measureReal_congr (Filter.EventuallyEqSet.inter .rfl Ioo_ae_eq_Ioc)
  have hd : Disjoint (Ioc 0 z) (Ioc z c) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [e, e, e, ← Ioc_union_Ioc_eq_Ioc hz hc, inter_union_distrib_left,
    measureReal_union (hd.mono inter_subset_right inter_subset_right) (h.meas.inter measurableSet_Ioc)
      (measure_ne_top_of_subset inter_subset_left h.finite)
      (measure_ne_top_of_subset inter_subset_left h.finite)]

private theorem empty_mass (h : Track I) (hc : z ≤ c) :
    volume.real (Ioo z c \ I) = c - z - volume.real (I ∩ Ioo z c) := by
  have hm := measureReal_inter_add_sdiff (μ := volume) (s := Ioo z c) h.meas measure_Ioo_lt_top.ne
  rw [inter_comm, Real.volume_real_Ioo_of_le hc] at hm
  linarith only [hm]

theorem reach (h : Track I) (hp : p ∈ Ioc 1 P) (hb : b ∈ Ioc 0 0.71)
    (hz : z ∈ Icc 0 1) (hc : c ∈ Icc z 1) :
    let u := volume.real (I ∩ Ioo 0 z)
    let m := volume.real (I ∩ Ioo 0 c)
    (∫ w in Ioo z c \ I, ω p (tailLen I w)) - rescue b I z c ≤
      ∫ y in (m+(z-u))..c, gap b y := by
  dsimp only
  have hm : MeasurableSet (Ioo z c \ I) := measurableSet_Ioo.diff h.meas
  have hsub : Ioo z c \ I ⊆ Ioo 0 c := sdiff_subset.trans (Ioo_subset_Ioo_left hz.1)
  have he : volume.real (Ioo z c \ I) =
      c - (volume.real (I ∩ Ioo 0 c) + (z - volume.real (I ∩ Ioo 0 z))) := by
    rw [empty_mass h hc.1, ← reach_mass h hz.1 hc.1]
    ring
  refine le_trans ?_ (gap_right hb.1 hm hsub he)
  have hi := (angle_int h hp).mono_set (hsub.trans (Ioo_subset_Ioo_right hc.2))
  have hg : IntegrableOn (gap b) (Ioo z c \ I) :=
    (gap_continuous b).integrableOn_Icc.mono_set (hsub.trans Ioo_subset_Icc_self)
  have hr : IntegrableOn (fun w => γ-gap b w) (Ioo z c \ I) :=
    (integrableOn_const (measure_ne_top_of_subset hsub measure_Ioo_lt_top.ne)).sub hg
  unfold rescue
  rw [← integral_sub hi.integrable hr.integrable]
  refine setIntegral_mono_on (hi.sub hr) hg hm ?_
  intro w hw
  have hw' := (hsub hw).1.le
  change ω p (tailLen I w) - (γ-gap b w) ≤ gap b w
  linarith only [(omega_mem hp (tailLen_mem h hw')).2]

theorem near (h : Track I) (hp : p ∈ Ioc 1 P) (hs : volume.real I ≤ 1)
    (hz : z ∈ Icc 0 1) :
    (∫ w in Ioo 0 z \ I, ω p (tailLen I w)) ≤
      (z - volume.real (I ∩ Ioo 0 z)) * ω P (volume.real I) := by
  have hi := (angle_int h hp).mono_set
    (show Ioo 0 z \ I ⊆ Ioo 0 1 from sdiff_subset.trans (Ioo_subset_Ioo_right hz.2))
  have hc : IntegrableOn (fun _ => ω P (volume.real I)) (Ioo 0 z \ I) :=
    integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  have hh : (∫ w in Ioo 0 z \ I, ω p (tailLen I w)) ≤
      ∫ _ in Ioo 0 z \ I, ω P (volume.real I) := by
    refine setIntegral_mono_on hi hc (measurableSet_Ioo.diff h.meas) ?_
    intro w hw
    have ht := tailLen_mem h hw.1.1.le
    exact (omega_le hp ht).trans (omega_mono ht.1 (measureReal_mono inter_subset_left h.finite) hs)
  rwa [setIntegral_const, empty_mass h hz.1, sub_zero, smul_eq_mul] at hh

end JointEntropy.Cross
