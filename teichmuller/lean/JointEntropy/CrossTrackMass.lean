import JointEntropy.CrossLineDefs

/-! Length identities for the three pieces of an untruncated line. The
angle is restricted to (0,1), but the part above 1 is not discarded. -/
open MeasureTheory Set
namespace JointEntropy.Cross
variable {I : Set ℝ} {z c : ℝ}

/-- The point 1 belongs to neither open interval, and is a null set. -/
theorem track_total (h : Track I) :
    volume.real I = volume.real (I ∩ Ioo 0 1) + volume.real (I ∩ Ioi 1) := by
  have he : I \ Ioi 1 = I ∩ Ioc 0 1 := by
    ext x
    exact ⟨fun hx => ⟨hx.1, h.sub hx.1, not_lt.mp hx.2⟩,
      fun hx => ⟨hx.1,not_lt.mpr hx.2.2⟩⟩
  have hae : I ∩ Ioo 0 1 =ᵐ[volume] I ∩ Ioc 0 1 :=
    ae_eq_set_inter (Filter.Eventually.of_forall fun _ => Iff.rfl) Ioo_ae_eq_Ioc
  rw [measureReal_congr hae, ← he, add_comm]
  exact (measureReal_inter_add_sdiff measurableSet_Ioi h.finite).symm

theorem track_cap {a b : ℝ} (hab : a ≤ b) (I : Set ℝ) :
    volume.real (I ∩ Ioo a b) ≤ b-a :=
  (measureReal_mono inter_subset_right measure_Ioo_lt_top.ne).trans_eq
    (Real.volume_real_Ioo_of_le hab)

/-- The lower endpoint is obtained by putting every hole at the right
of the occupied part of (z,c). -/
theorem track_position (hz : z ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc z 1)
    (he : volume.real (I ∩ Ioo 0 z) + volume.real (I ∩ Ioo z c) =
      volume.real (I ∩ Ioo 0 c)) :
    let u := volume.real (I ∩ Ioo 0 z)
    let m := volume.real (I ∩ Ioo 0 c)
    let v := volume.real (I ∩ Ioo c 1)
    u ∈ Icc (0:ℝ) z ∧ u ≤ m ∧ c ∈ Icc (m+(z-u)) (1-v) := by
  intro u m v
  have h : 0 ≤ volume.real (I ∩ Ioo z c) := measureReal_nonneg
  refine ⟨⟨measureReal_nonneg,(track_cap hz.1 I).trans_eq (sub_zero _)⟩, ?_, ?_, ?_⟩
  · unfold u m
    linarith only [h,he]
  · unfold u m
    linarith only [track_cap hc.1 I,he]
  · unfold v
    linarith only [track_cap hc.2 I]

end JointEntropy.Cross
