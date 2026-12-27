import JointEntropy.PentNormal
import JointEntropy.MinAxisGood
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site Ramp
variable {m : ℕ} {p L : ℝ}
def extra (L : ℝ) (X : Set (Fin m)) := ∫ x in strip X, max (x-L) 0

theorem sub_strip {X Y : Set (Fin m)} (h : X ⊆ Y) : strip X ⊆ strip Y := by
  intro x hx;obtain ⟨i,hi,ht⟩ := mem_strip.mp hx;exact mem_strip.mpr ⟨i,h hi,ht⟩

theorem strip_int (X : Set (Fin m)) {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (strip X) :=
  hf.integrableOn_Icc.mono_set ((strip_sub X).trans Ioo_subset_Icc_self)

theorem extra_diff (hL : L ≤ 1) {X Y : Set (Fin m)} (h : X ⊆ Y) :
    extra L Y ≤ (1-L)*(frac Y-frac X)+extra L X := by
  have hc : Continuous (fun x : ℝ => 1-L-max (x-L) 0) := by fun_prop
  have ht := setIntegral_mono_set (strip_int Y hc)
    (ae_restrict_of_forall_mem (strip_measurable Y) (fun x hx =>
      sub_nonneg.mpr (max_le (sub_le_sub (strip_sub Y hx).2.le le_rfl) (sub_nonneg.mpr hL))))
    (Filter.Eventually.of_forall (sub_strip h))
  have he (A : Set (Fin m)) : (∫ x in strip A, 1-L-max (x-L) 0) = frac A*(1-L)-extra L A := by
    rw [integral_sub (strip_int A continuous_const) (strip_int A (by fun_prop)),setIntegral_const,
      strip_volume,smul_eq_mul,extra]
  rw [he,he] at ht;linarith only [ht]

theorem extra_upper (hL : L ≤ 1) (X : Set (Fin m)) : extra L X ≤ (1-L)*frac X := by
  simpa [extra,strip,frac] using extra_diff hL (empty_subset X)

theorem extra_interval (hl : 0 ≤ L) {f : ℝ} (hf : 0 ≤ f) :
    (∫ x in Ioo (0:ℝ) f, max (x-L) 0) = (max (f-L) 0)^2/2 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hf]
  have hz {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ L) :
      (∫ x in (0:ℝ)..s, max (x-L) 0) = 0 := by
    rw [intervalIntegral.integral_of_le hs]
    exact (setIntegral_congr_fun measurableSet_Ioc (show EqOn (fun x => max (x-L) 0)
      (fun _ => 0) (Ioc (0:ℝ) s) from fun _ hx => max_eq_right (sub_nonpos.mpr (hx.2.trans ht)))).trans
      (integral_zero _ _)
  rcases le_total f L with h|h
  · rw [hz hf h,max_eq_right (sub_nonpos.mpr h)];norm_num
  have hc : Continuous (fun x : ℝ => max (x-L) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 L)
    (hc.intervalIntegrable L f),hz hl le_rfl,zero_add,intervalIntegral.integral_of_le h,
    setIntegral_congr_fun measurableSet_Ioc (show EqOn (fun x => max (x-L) 0)
      (fun x => x-L) (Ioc L f) from fun _ hx => max_eq_left (sub_nonneg.mpr hx.1.le)),
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr h)]
  ring

theorem extra_good (hl : 0 ≤ L) {X : Set (Fin m)} (h : ¬MinAxis.bad X) :
    extra L X = (max (frac X-L) 0)^2/2 := by
  rw [extra,setIntegral_congr_set (strip_lower (MinAxis.good_lower h)),extra_interval hl (frac_mem X).1]

end JointEntropy.Grid.Pent
