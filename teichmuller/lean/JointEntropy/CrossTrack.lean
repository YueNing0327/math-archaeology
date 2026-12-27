import JointEntropy.CrossTrackMass
import JointEntropy.CrossAngle
import JointEntropy.CrossReach
import JointEntropy.CrossUpperLine
import JointEntropy.CrossBeyond

/-! min-coordinate.md §§3–4. Combine the three real integrals on the
same physical line. The middle interval alone uses the rescue term;
the region above the cutoff alone uses the upper allowance. -/
open MeasureTheory Set
namespace JointEntropy.Cross
variable {I : Set ℝ} {b p z c : ℝ}

/-- Realization of the short-row scalar data, including the length
above the angle cutoff. All unpaid boundary points have measure zero. -/
private theorem track_short (h : Track I) (hp : p ∈ Ioc (1:ℝ) P)
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hz : z ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc z 1)
    (hs : volume.real I ≤ 1) :
    angle p I ≤ z+rescue b I z c+portion b I z c+rebate b z := by
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨hz.1.trans hc.1,hc.2⟩
  have hsplit := reach_mass h hz.1 hc.1
  obtain ⟨hu,hum,hpos⟩ := track_position hz hc hsplit
  have hsum : volume.real I = volume.real (I ∩ Ioo 0 c) +
      volume.real (I ∩ Ioo c 1) + volume.real (I ∩ Ioi 1) := by
    rw [reach_mass h hc'.1 hc'.2, track_total h]
  have hpaid := short_line hb ⟨h.pos,hs⟩ hz hu hum measureReal_nonneg measureReal_nonneg hsum hpos
  have hn := near h hp hs hz
  have hr := reach h hp hb hz hc
  have hupp := upper_line h hp hb hs hc'
  have hlen : volume.real (I ∩ Ioo z c) =
      volume.real (I ∩ Ioo 0 c)-volume.real (I ∩ Ioo 0 z) := by linarith only [hsplit]
  dsimp only [shortCost] at hpaid hr hupp
  rw [angle_cut h hp hz hc, portion, rebate]
  simp only [ite_eq_left hs, hlen]
  linarith only [hn,hr,hupp,hpaid]

theorem track (h : Track I) (hp : p ∈ Ioc (1:ℝ) P)
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hz : z ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc z 1) :
    angle p I ≤ z+rescue b I z c+portion b I z c+rebate b z := by
  rcases le_or_gt (volume.real I) 1 with hs|hs
  · exact track_short h hp hb hz hc hs
  · exact beyond h hp hb hs hz hc

private theorem full_near (h : Track I) (hp : p ∈ Ioc (1:ℝ) P) (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ w in Ioo 0 z \ I, ω p (tailLen I w)) ≤ z*γ := by
  have hs : Ioo 0 z \ I ⊆ Ioo (0:ℝ) 1 :=
    sdiff_subset.trans (Ioo_subset_Ioo_right hz.2)
  have hf : volume (Ioo 0 z \ I) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have hi := (angle_int h hp).mono_set hs
  have hbound : (∫ w in Ioo 0 z \ I, ω p (tailLen I w)) ≤ (∫ _ in Ioo 0 z \ I, γ) :=
    setIntegral_mono_on hi (integrableOn_const hf) (measurableSet_Ioo.diff h.meas)
      fun w hw => (omega_mem hp (tailLen_mem h hw.1.1.le)).2
  rw [setIntegral_const, smul_eq_mul] at hbound
  have hlen : volume.real (Ioo 0 z \ I) ≤ z :=
    (measureReal_mono sdiff_subset measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo_of_le hz.1, sub_zero])
  exact hbound.trans (mul_le_mul_of_nonneg_right hlen (by norm_num [γ]))

/-- When the good rows reach the whole angular interval no occupied
point allowance is used, regardless of the total row length. -/
theorem track_full (h : Track I) (hp : p ∈ Ioc (1:ℝ) P)
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hz : z ∈ Icc (0:ℝ) 1) :
    angle p I ≤ z+rescue b I z 1+rebate b z := by
  have hc : (1:ℝ) ∈ Icc z 1 := ⟨hz.2,le_rfl⟩
  obtain ⟨hu,hum,hpos⟩ := track_position hz hc (reach_mass h hz.1 hz.2)
  let l := volume.real (I ∩ Ioo 0 1)+(z-volume.real (I ∩ Ioo 0 z))
  have hl : 0 ≤ l := add_nonneg (hu.1.trans hum) (sub_nonneg.mpr hu.2)
  have hgap : (∫ w in l..(1:ℝ), gap b w) ≤ 0.19*b := by
    rw [intervalIntegral.integral_of_le hpos.1, integral_Ioc_eq_integral_Ioo]
    have hi : IntegrableOn (gap b) (Ioo (0:ℝ) 1) :=
      (gap_continuous b).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact (setIntegral_mono_set hi (.of_forall fun _ => le_max_left _ _)
      (.of_forall fun _ hy => Ioo_subset_Ioo_left hl hy)).trans (gap_bound hb)
  have hmid := (reach h hp hb hz hc).trans hgap
  have hn := full_near h hp hz
  unfold γ at hn
  rw [angle_cut h hp hz hc, Ioo_self, empty_sdiff, setIntegral_empty, add_zero, rebate]
  linarith only [hn,hmid,hb.1,min_le_left z b,min_le_right z b]

end JointEntropy.Cross
