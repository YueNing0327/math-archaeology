/-
SPDX-License-Identifier: Apache-2.0
Identification of the centering constant and the exact exponential moment.
-/
import FixedAlphabet
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.Pi
open Filter MeasureTheory

open scoped Topology ENNReal
noncomputable section
namespace DualClock

def density (x : ℝ) := ENNReal.ofReal (Real.exp (-x))
def exponential := (volume.restrict (Set.Ioi (0:ℝ))).withDensity density

theorem density_measurable : Measurable density := (measurable_id.neg.exp).ennreal_ofReal

theorem exponential_map : exponential.map (fun x => -Real.log x) = raw := by
  have hi : IsFiniteMeasure exponential := by
    constructor
    rw [exponential,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold density
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hlog : Measurable (fun x => -Real.log x) := Real.measurable_log.neg
  have he : ((fun x => -Real.log x) ⁻¹' Set.Iic t) ∩ Set.Ioi 0 = Set.Ici (Real.exp (-t)) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Iic,Set.mem_Ioi,Set.mem_Ici]
    constructor
    · rintro ⟨h,hx⟩
      exact (Real.exp_le_exp.mpr (by linarith only [h] : -t ≤ Real.log x)).trans_eq (Real.exp_log hx)
    · intro h
      have hx := (Real.exp_pos _).trans_le h
      have ht := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at ht
      exact ⟨by linarith only [ht],hx⟩
  rw [Measure.map_apply hlog measurableSet_Iic,exponential,withDensity_apply _ (hlog measurableSet_Iic),
    Measure.restrict_restrict (hlog measurableSet_Iic),he,← restrict_Ioi_eq_restrict_Ici,raw_cdf]
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
    (Eventually.of_forall fun x => (Real.exp_pos _).le),integral_exp_neg_Ioi]

theorem raw_formula (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂raw) = ∫ x in Set.Ioi 0, Real.exp (-x) * f (-Real.log x) := by
  rw [← exponential_map,integral_map (φ := fun x => -Real.log x) Real.measurable_log.neg.aemeasurable hf.aestronglyMeasurable,
    exponential,integral_withDensity_eq_integral_toReal_smul density_measurable
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [density,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem center_eq : center = Real.eulerMascheroniConstant := by
  rw [center,raw_formula (fun x => x) measurable_id,Real.eulerMascheroniConstant_eq_neg_deriv,
    Real.deriv_Gamma_one_eq_integral_log,← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

def expScore (s x : ℝ) := Real.exp (s*(x-center))

def mg (s : ℝ) := Real.exp (-(s*center)) * Real.Gamma (1-s)

def Λinf (s : ℝ) := Real.log (Real.Gamma (1-s)) - s * Real.eulerMascheroniConstant

theorem mg_pos {s : ℝ} (hs : s < 1) : 0 < mg s :=
  mul_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (sub_pos.mpr hs))

theorem log_mg {s : ℝ} (hs : s < 1) : Real.log (mg s) = Λinf s := by
  rw [mg,Real.log_mul (Real.exp_pos _).ne' (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne',
    Real.log_exp,center_eq,Λinf]
  ring

theorem mg_formula {s : ℝ} (hs : s < 1) : (∫ x, expScore s x ∂raw) = mg s := by
  rw [raw_formula _ (by unfold expScore; fun_prop),mg,
    Real.Gamma_eq_integral (sub_pos.mpr hs),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [expScore,Real.rpow_def_of_pos (Set.mem_Ioi.mp hx)]
  have he : s*(-Real.log x - center) = -(s*center)+Real.log x*(1-s-1) := by ring
  rw [he,Real.exp_add]
  ring

theorem score_int {s : ℝ} (hs : s < 1) : Integrable (expScore s) raw := by
  by_contra h
  exact (mg_pos hs).ne' ((mg_formula hs).symm.trans (integral_undef h))

end DualClock
