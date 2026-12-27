import JointEntropy.PentExteriorCurve

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

def rate (Z y : ℝ) := if Z < y then curve (y/Z)/Z else 0

theorem rate_meas {Y : Type*} [MeasurableSpace Y] {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => rate (f z) (g z)) :=
  ((curve_meas.comp (hg.div hf)).div hf).ite (measurableSet_lt hf hg) measurable_const

theorem rate_mem (hZ : 0 < Z) (y : ℝ) : rate Z y ∈ Icc 0 (8.94/Z) := by
  unfold rate
  split
  · rename_i h
    exact ⟨div_nonneg (curve_nn (div_pos (hZ.trans h) hZ)) hZ.le,
      div_le_div_of_nonneg_right (curve_cap ((one_le_div hZ).mpr h.le)) hZ.le⟩
  exact left_mem_Icc.mpr (by positivity)

theorem rate_int (hZ : 0 < Z) {S : Set ℝ} (hfin : volume S ≠ ⊤) : IntegrableOn (rate Z) S := by
  refine IntegrableOn.of_bound hfin.lt_top (rate_meas measurable_const measurable_id).aestronglyMeasurable
    (8.94/Z) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (rate_mem hZ y).1]
  exact (rate_mem hZ y).2

theorem segment_value (hZ : 0 < Z) {b : ℝ} (hb : 1 ≤ b) :
    (∫ y in Ioo Z (b*Z), rate Z y) = primitive b := by
  have hz := le_mul_of_one_le_left hZ.le hb
  rw [setIntegral_congr_fun measurableSet_Ioo (show EqOn (rate Z) (fun y => curve (y/Z)/Z)
      (Ioo Z (b*Z)) from fun _ hy => ite_eq_left hy.1),integral_div,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hz,intervalIntegral.integral_comp_div curve hZ.ne',
    div_self hZ.ne',mul_div_cancel_right₀ _ hZ.ne',smul_eq_mul,mul_div_cancel_left₀ _ hZ.ne',
    intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo,curve_integral hb]

theorem tangent (hZ : 0 < Z) {b : ℝ} (hb : 1 ≤ b) {S : Set ℝ} (hm : MeasurableSet S)
    (hf : volume S ≠ ⊤) (hs : S ⊆ Ioi Z) :
    (∫ y in S, rate Z y) ≤ primitive b - (b-1)*curve b + curve b*(volume.real S/Z) := by
  let T := Ioo Z (b*Z)
  let f := fun y => rate Z y - curve b/Z
  have hi {S : Set ℝ} (h : volume S ≠ ⊤) : IntegrableOn f S :=
    (rate_int hZ h).sub (integrableOn_const h)
  have hT : MeasurableSet T := measurableSet_Ioo
  have ht : volume T ≠ ⊤ := measure_Ioo_lt_top.ne
  have hp := zero_lt_one.trans_le hb
  have hlo (y : ℝ) (hy : y ∈ T) : 0 ≤ f y := by
    unfold f
    rw [rate,ite_eq_left hy.1]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (curve_anti (div_pos (hZ.trans hy.1) hZ)
      hp ((div_le_iff₀ hZ).mpr hy.2.le)) hZ.le)
  have hup (y : ℝ) (hy : y ∈ S) (hy' : y ∉ T) : f y ≤ 0 := by
    have hy₀ : Z < y := hs hy
    have h : b*Z ≤ y := le_of_not_gt fun h => hy' ⟨hy₀,h⟩
    unfold f
    rw [rate,ite_eq_left hy₀]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (curve_anti hp (div_pos (hZ.trans hy₀) hZ)
      ((le_div_iff₀ hZ).mpr h)) hZ.le)
  have h : (∫ y in S, f y) ≤ ∫ y in T, f y := by
    have h₁ : (∫ y in S, f y) ≤ ∫ y in S, T.indicator f y := by
      refine setIntegral_mono_on (hi hf) ((hi hf).indicator hT) hm fun y hy => ?_
      by_cases hy' : y ∈ T
      · rw [indicator_of_mem hy']
      rw [indicator_of_notMem hy']; exact hup y hy hy'
    rw [setIntegral_indicator hT] at h₁
    refine h₁.trans (setIntegral_mono_set (hi ht) (ae_restrict_of_forall_mem hT hlo) ?_)
    exact Filter.Eventually.of_forall fun _ h => h.2
  unfold f at h
  rw [integral_sub (rate_int hZ hf) (integrableOn_const hf),integral_sub (rate_int hZ ht)
    (integrableOn_const ht),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    show T = Ioo Z (b*Z) from rfl,segment_value hZ hb,
    Real.volume_real_Ioo_of_le (le_mul_of_one_le_left hZ.le hb)] at h
  field_simp at h ⊢
  linarith only [h]

end JointEntropy.Grid.PentExterior
