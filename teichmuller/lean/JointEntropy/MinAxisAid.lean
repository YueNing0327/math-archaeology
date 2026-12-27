import JointEntropy.MinAxisDefs2
import JointEntropy.MinAxisTile
import JointEntropy.TransferScale
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The short-width rebate has a constant part and a triangular part.
Only the latter is affected by moving the set away from zero. Its
integral is bounded without assuming the set has a finite first moment. -/

open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Ramp

variable {E : Set ℝ} {x b : ℝ} {m : ℕ}

private theorem triangle_int (hm : MeasurableSet E) (hs : E ⊆ Ioi 0)
    (hf : volume E ≠ ⊤) (hb : 0 ≤ b) :
    IntegrableOn (fun z => max 0 (b-z)) E := by
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hf)
    (show Continuous (fun z => max 0 (b-z)) by fun_prop).aestronglyMeasurable b ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le hb (sub_le_self _ (hs hz).le)

private theorem triangle_cap (hm : MeasurableSet E) (hs : E ⊆ Ioi 0)
    (hf : volume E ≠ ⊤) (hb : 0 ≤ b) :
    (∫ z in E, max 0 (b-z)) ≤ b^2/2 := by
  have hi := triangle_int hm hs hf hb
  have hj : IntegrableOn (fun z => b-z) (Ioo 0 b) :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h : (∫ z in E, max 0 (b-z)) ≤ ∫ z in Ioo 0 b, b-z := by
    rw [← integral_indicator hm, ← integral_indicator measurableSet_Ioo]
    refine integral_mono (hi.integrable_indicator hm) (hj.integrable_indicator measurableSet_Ioo) ?_
    intro z
    by_cases hzb : z ∈ Ioo 0 b
    · rw [indicator_of_mem hzb]
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz, max_eq_right (sub_nonneg.mpr hzb.2.le)]
      rw [indicator_of_notMem hz]
      exact sub_nonneg.mpr hzb.2.le
    rw [indicator_of_notMem hzb]
    by_cases hz : z ∈ E
    · have hle : b ≤ z := le_of_not_gt fun h => hzb ⟨hs hz,h⟩
      rw [indicator_of_mem hz, max_eq_left (sub_nonpos.mpr hle)]
    rw [indicator_of_notMem hz]
  have hid : IntegrableOn (fun z : ℝ => z) (Ioo 0 b) :=
    continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine h.trans_eq ?_
  rw [integral_sub (integrableOn_const measure_Ioo_lt_top.ne).integrable hid.integrable,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hb,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb, integral_id]
  ring

private theorem split_aid (hb : b ≤ 0.71) :
    aid b = fun z => 0.15*b + 0.70*max 0 (b-z) := by
  funext z
  rw [aid, ite_eq_left hb, Cross.rebate]
  rcases le_total z b with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]
  ring

theorem aid_int (hm : MeasurableSet E) (hs : E ⊆ Ioi 0) (hf : volume E ≠ ⊤) :
    IntegrableOn (aid (volume.real E)) E := by
  have hi := triangle_int hm hs hf (measureReal_nonneg (s := E) (μ := volume))
  by_cases h : volume.real E ≤ 0.71
  · rw [split_aid h]
    exact (integrableOn_const hf).add (hi.integrable.const_mul _)
  rw [show aid (volume.real E) = fun z => max 0 (volume.real E-z) from
    funext fun _ => ite_eq_right h]
  exact hi

theorem aid_cap (hm : MeasurableSet E) (hs : E ⊆ Ioi 0) (hf : volume E ≠ ⊤) :
    (∫ z in E, aid (volume.real E) z) ≤ (volume.real E)^2/2 := by
  have hb : 0 ≤ volume.real E := measureReal_nonneg
  have hc := triangle_cap hm hs hf hb
  by_cases h : volume.real E ≤ 0.71
  · rw [split_aid h, integral_add (integrableOn_const hf).integrable
      ((triangle_int hm hs hf hb).integrable.const_mul 0.70),
      setIntegral_const, smul_eq_mul, integral_const_mul]
    linarith only [hc]
  simpa only [aid,ite_eq_right h] using hc

private theorem stretch_moment (hx : 0 < x) (X : Set (Fin m)) :
    (∫ z in stretch x X, z) = (∫ z in strip X, z)/x^2 := by
  have h := integral_resize (inv_pos.mpr hx) (strip X) (fun z : ℝ => z)
  rw [integral_div, div_eq_iff (inv_pos.mpr hx).ne'] at h
  exact h.trans (by ring)

theorem fund (hx : 0 < x) (X : Set (Fin m)) :
    (∑ i ∈ X.toFinset, ∫ z in tile x i, z + aid (nlen x X) z) ≤ Site.B X 1 / x^2 := by
  have hi : IntegrableOn (fun z : ℝ => z) (stretch x X) := by
    refine (continuous_id'.integrableOn_Icc (a := 0) (b := x⁻¹)).mono_set ?_
    intro z hz
    exact ⟨(stretch_sub hx X hz).le, ((div_lt_one (inv_pos.mpr hx)).mp (strip_sub X hz).2).le⟩
  have hm := stretch_meas x X
  have hs := stretch_sub hx X
  have hf := stretch_finite hx X
  have hj := aid_int hm hs hf
  have hc := aid_cap hm hs hf
  rw [stretch_volume hx] at hj hc
  have he : stretch x X = ⋃ i ∈ X.toFinset, tile x i := by
    ext z
    simp only [mem_stretch, mem_iUnion, Set.mem_toFinset, exists_prop]
  have hsum : (∫ z in stretch x X, z + aid (nlen x X) z) =
      ∑ i ∈ X.toFinset, ∫ z in tile x i, z + aid (nlen x X) z := by
    rw [he]
    refine integral_biUnion_finset _ (fun i _ => tile_meas x i)
      (fun _ _ _ _ h => tile_disjoint x h) fun i h => (hi.add hj).mono_set ?_
    exact fun _ hz => mem_stretch.mpr ⟨i, Set.mem_toFinset.mp h,hz⟩
  rw [← hsum, integral_add hi.integrable hj.integrable, stretch_moment hx, Site.B,
    len_one, cut, inter_eq_self_of_subset_left (strip_sub X)]
  exact (add_le_add_right hc _).trans_eq (by unfold nlen; ring)

end JointEntropy.Grid.MinAxis
