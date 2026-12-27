import JointEntropy.PentExteriorSplit

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}
open Function

theorem product_bound {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (fs : volume S ≠ ⊤) (ft : volume T ≠ ⊤) {F : ℝ → ℝ → ℝ}
    (hm : Measurable (uncurry F)) {b : ℝ} (hb : ∀ x ∈ S, ∀ y ∈ T, F x y ∈ Icc (0:ℝ) b) :
    Integrable (uncurry F) ((volume.restrict S).prod (volume.restrict T)) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact fs.lt_top⟩
  have : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact ft.lt_top⟩
  refine Integrable.of_bound hm.aestronglyMeasurable b ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hs.prod ht)] with z hz
  have h := hb z.1 hz.1 z.2 hz.2
  exact (Real.norm_of_nonneg h.1).le.trans h.2

def slope (p z : ℝ) := ω p (1-z)/(1-z)
def unitFee (p s z : ℝ) := min 1 (s/(1-z))*density p s

theorem slope_integral (hp : 1 < p) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, unitFee p s z) = slope p z := by
  have h := sub_pos.mpr hz.2
  have he (s : ℝ) : unitFee p s z = min s (1-z)*density p s / (1-z) := by
    have heq : min 1 (s/(1-z)) = min s (1-z)/(1-z) := by rw [← min_div_div_right h.le,div_self h.ne',min_comm]
    rw [unitFee,heq,div_mul_eq_mul_div]
  simp_rw [he]
  rw [integral_div,integral_cap hp ⟨h.le,sub_le_self _ hz.1.le⟩,slope]

theorem fee_swap (hp : 2 ≤ p) (h : Track I) {u : ℝ} (hu : 0 ≤ u) :
    PentProjection.inner p I u ≤ ∫ z in I ∩ Ioo u 1, slope p z := by
  have hp₁ : 1 < p := by linarith
  let S := I ∩ Ioo u 1
  have hm : MeasurableSet S := h.meas.inter measurableSet_Ioo
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset inter_subset_left h.finite
  have hi : Integrable (uncurry (unitFee p))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict S)) := by
    refine product_bound measurableSet_Ioo hm measure_Ioo_lt_top.ne hf (by
      unfold unitFee uncurry density; fun_prop) (b := (1-1/p)*p*(p-1)) ?_
    intro s hs z hz
    have hc := density_nonneg hp₁ hs
    have ha : 0 ≤ min 1 (s/(1-z)) := le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hz.2.2.le))
    refine ⟨mul_nonneg ha hc,(mul_le_of_le_one_left hc (min_le_left _ _)).trans ?_⟩
    have hp₀ := zero_lt_one.trans hp₁
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hp₀).mpr hp₁.le))
      hp₀.le) (sub_nonneg.mpr hp₁.le)) (Real.rpow_le_one (sub_nonneg.mpr hs.2.le)
      (sub_le_self _ hs.1.le) (sub_nonneg.mpr hp))
  have hh : (∫ z in S, slope p z) = ∫ z in S, ∫ s in Ioo (0:ℝ) 1, unitFee p s z :=
    setIntegral_congr_fun hm fun z hz => (slope_integral hp₁ ⟨hu.trans_lt hz.2.1,hz.2.2⟩).symm
  rw [show I ∩ Ioo u 1 = S from rfl,hh,← integral_integral_swap hi]
  refine integral_mono_of_nonneg ?_ hi.integral_prod_left ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (le_min hs.1.le (setIntegral_nonneg hm fun _ hy => le_min zero_le_one
      (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le)))) (density_nonneg hp₁ hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  unfold unitFee
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (density_nonneg hp₁ hs)

end JointEntropy.Grid.PentExterior
