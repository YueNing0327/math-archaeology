import JointEntropy.MinAxisDefs2
import JointEntropy.CrossTrack
import JointEntropy.CrossHoles
import JointEntropy.CrossFloor

/-! On one physical track the reached and remote regions are disjoint.
The first pays the gap subsidy and the low occupied-point allowance;
the second pays the remote allowance, including any tail above 1. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open JointEntropy.Cross

variable {U : Set ℝ} {b h z p : ℝ}

private theorem remote_int (hu : Track U) (b c : ℝ) :
    IntegrableOn (allowance b (volume.real U) (volume.real (U ∩ Ioi 1)) U) (U ∩ Ioi c) := by
  have hf : volume (U ∩ Ioi c) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hu.finite
  by_cases hs : volume.real U ≤ 1
  · unfold allowance
    simp only [ite_eq_left hs]
    exact (integrableOn_const hf).integrable.add ((holes_int hu c).const_mul _)
  · let a := b/volume.real U + 2*Real.sqrt ((1+volume.real (U ∩ Ioi 1))/b)-3
    have he : allowance b (volume.real U) (volume.real (U ∩ Ioi 1)) U =
        (Ioi 1).indicator (fun _ => a) := by
      ext y
      simp only [allowance, ite_eq_right hs, indicator_apply, mem_Ioi, a]
    rw [he]
    exact (integrableOn_const hf).integrable.indicator measurableSet_Ioi

private def cutoff (z h : ℝ) := if h < 1 then max z h else 1

private def remote (b h : ℝ) (U : Set ℝ) (y : ℝ) :=
  if h < 1 then allowance b (volume.real U) (volume.real (U ∩ Ioi 1)) U y else 0

private theorem disjoint_regions (b h z : ℝ) (U : Set ℝ) :
    let c := cutoff z h
    (Ioi z).indicator (fuel b h U) =
      (Ioo z c \ U).indicator (fun y => γ-gap b y) +
      (U ∩ Ioo z c).indicator (fun _ => low (volume.real U)) +
      (U ∩ Ioi c).indicator (remote b h U) := by
  intro c
  funext y
  simp only [Pi.add_apply, indicator_apply, mem_Ioi, mem_sdiff, mem_inter_iff, mem_Ioo,
    fuel, remote, c, cutoff]
  by_cases ht : h < 1
  · simp only [ht, true_and, ite_true, max_lt_iff, lt_max_iff]
    split_ifs <;> grind
  · simp only [ht, false_and, ite_false, ite_self, add_zero]
    split_ifs <;> grind

private theorem split_income (hu : Track U) (b h z : ℝ) :
    let c := cutoff z h
    IntegrableOn (fuel b h U) (Ioi z) ∧
    (∫ y in Ioi z, fuel b h U y) =
      rescue b U z c + volume.real (U ∩ Ioo z c)*low (volume.real U) +
        ∫ y in U ∩ Ioi c, remote b h U y := by
  intro c
  have hi : IntegrableOn (fun y => γ-gap b y) (Ioo z c \ U) := by
    have hc : Continuous (fun y => γ-gap b y) := continuous_const.sub (gap_continuous b)
    exact hc.integrableOn_Icc.mono_set (sdiff_subset.trans Ioo_subset_Icc_self)
  have hj : IntegrableOn (fun _ => low (volume.real U)) (U ∩ Ioo z c) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_left hu.finite)
  have hk : IntegrableOn (remote b h U) (U ∩ Ioi c) := by
    unfold remote
    by_cases hh : h < 1
    · simpa only [ite_eq_left hh] using remote_int hu b c
    · simp only [ite_eq_right hh]
      exact integrableOn_const (measure_ne_top_of_subset inter_subset_left hu.finite)
  have hi' := hi.integrable_indicator (measurableSet_Ioo.diff hu.meas)
  have hj' := hj.integrable_indicator (hu.meas.inter measurableSet_Ioo)
  have hk' := hk.integrable_indicator (hu.meas.inter measurableSet_Ioi)
  have he := disjoint_regions b h z U
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mp
    rw [he]
    exact (hi'.add hj').add hk'
  · rw [← integral_indicator measurableSet_Ioi, he, integral_add' (hi'.add hj') hk',
      integral_add' hi' hj', integral_indicator (measurableSet_Ioo.diff hu.meas),
      integral_indicator (hu.meas.inter measurableSet_Ioo),
      integral_indicator (hu.meas.inter measurableSet_Ioi), setIntegral_const, smul_eq_mul]
    rfl

theorem fuel_int (hu : Track U) (_hb : b ∈ Ioc (0:ℝ) 0.71) (_hh : 0 ≤ h) :
    IntegrableOn (fuel b h U) (Ioi (0:ℝ)) :=
  (split_income hu b h 0).1

private theorem low_nonneg_of_pos {s : ℝ} (hs : 0 < s) : 0 ≤ low s := by
  unfold low
  split
  · rename_i hs'
    have h₀ : 0 ≤ floorU s := le_min (by norm_num) (by positivity)
    exact (h₀.trans (floor_le_U ⟨hs,hs'⟩)).trans (min_le_right _ _)
  · exact le_rfl

/-- Ordinary tracks use (8) with the actual cutoff; when all low
positions are reached the remaining occupied credit is nonnegative.
Tracks beyond 1 pay only the angular cap and their escrow. -/
theorem fuel_track (hu : Track U) (hp : p ∈ Ioc (1:ℝ) P) (hb : b ∈ Ioc (0:ℝ) 0.71)
    (_hh : 0 ≤ h) (hz : 0 < z) :
    angle p U + escrow z ≤ z+aid b z+
      (∫ y in Ioi (0:ℝ), if z < min 1 y then fuel b h U y else 0) := by
  rw [escrow, aid, ite_eq_left hb.2]
  rcases le_or_gt 1 z with hz'|hz'
  · have he (y : ℝ) : ¬ z < min 1 y := not_lt.mpr ((min_le_left _ _).trans hz')
    simp_rw [ite_eq_left hz', ite_eq_right (he _), integral_zero, add_zero, rebate]
    linarith only [(angle_cap hu hp).1, min_le_right z b, hb.1]
  have he : (fun y => if z < min 1 y then fuel b h U y else 0) =
      (Ioi z).indicator (fuel b h U) := by
    funext y
    simp [indicator_apply, lt_min_iff, hz']
  rw [ite_eq_right hz'.not_ge, add_zero, he, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hz.le), (split_income hu b h z).2]
  by_cases hh : h < 1
  · have hc : max z h ∈ Icc z (1:ℝ) := ⟨le_max_left _ _, max_le hz'.le hh.le⟩
    have ht := track hu hp hb ⟨hz.le,hz'.le⟩ hc
    have haux (q : ℝ) : (if volume.real U ≤ 1 then q*Q (volume.real U) else 0) =
        q*low (volume.real U) := by simp [low, mul_ite]
    rw [portion, haux] at ht
    simp only [cutoff, remote, ite_eq_left hh]
    linarith only [ht]
  · have ht := track_full hu hp hb ⟨hz.le,hz'.le⟩
    simp only [cutoff, remote, ite_eq_right hh, integral_zero, add_zero]
    linarith only [ht, mul_nonneg (measureReal_nonneg (μ := volume) (s := U ∩ Ioo z 1))
      (low_nonneg_of_pos hu.pos)]

end JointEntropy.Grid.MinAxis
