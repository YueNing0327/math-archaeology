/-
SPDX-License-Identifier: Apache-2.0
The actual independent max-stable clocks, constructed from their CDF.
The centering constant is their mean; no special-function evaluation is needed.
-/
import GibbsLedger
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Filter
open scoped Topology ENNReal

open RankRead RankRead.Law
noncomputable section
namespace DualClock

def distribution : StieltjesFunction ℝ where
  toFun t := Real.exp (-Real.exp (-t))
  mono' := fun _ _ h => Real.exp_le_exp.mpr
    (neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h)))
  right_continuous' _ :=
    (continuous_id.neg.rexp.neg.rexp.continuousAt).continuousWithinAt

theorem at_left : Tendsto distribution atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

theorem at_right : Tendsto distribution atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.neg.rexp
  rw [neg_zero,Real.exp_zero] at h
  exact h

def raw := distribution.measure

instance raw_probability : IsProbabilityMeasure raw where
  measure_univ := by
    rw [raw,distribution.measure_univ at_left at_right,sub_zero,ENNReal.ofReal_one]

theorem raw_cdf (t : ℝ) :
    raw (Set.Iic t) = ENNReal.ofReal (Real.exp (-Real.exp (-t))) := by
  rw [raw,distribution.measure_Iic at_left,sub_zero]
  rfl

theorem raw_tail (t : ℝ) :
    raw {x | t < ‖x‖} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have h₁ : raw (Set.Iic (-t)) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    rw [raw_cdf,neg_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (by linarith only [Real.add_one_le_exp t])))
  have h₂ : raw (Set.Iic t)ᶜ ≤ ENNReal.ofReal (Real.exp (-t)) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
    change raw.real (Set.Iic t)ᶜ ≤ _
    rw [probReal_compl_eq_one_sub measurableSet_Iic,measureReal_def,raw_cdf,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    linarith only [Real.add_one_le_exp (-Real.exp (-t))]
  have hsub : {x : ℝ | t < ‖x‖} ⊆ Set.Iic (-t) ∪ (Set.Iic t)ᶜ := by
    intro x hx
    change t < ‖x‖ at hx
    rw [Real.norm_eq_abs,lt_abs] at hx
    exact hx.elim (fun h => Or.inr (not_le.mpr h))
      (fun h => Or.inl (show x ≤ -t by linarith only [h]))
  rw [two_mul,ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))

theorem raw_integrable : Integrable (id : ℝ → ℝ) raw := by
  refine ⟨measurable_id.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  simp only [id_eq]
  rw [lintegral_eq_lintegral_meas_lt raw (f := fun x : ℝ => ‖x‖)
    (Eventually.of_forall fun x => norm_nonneg x) measurable_id.norm.aemeasurable]
  have hi : Integrable (fun t : ℝ => 2 * Real.exp (-t))
      (volume.restrict (Set.Ioi 0)) := (integrableOn_exp_neg_Ioi 0).const_mul 2
  refine lt_of_le_of_lt (lintegral_mono (fun t => ?_))
    ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  simp only [Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) (Real.exp_pos _))]
  simpa only [Real.norm_eq_abs] using raw_tail t

def center := ∫ x, x ∂raw

abbrev Sample (n : ℕ) := Fin n → ℝ

def clock (n : ℕ) : Measure (Sample n) := Measure.pi (fun _ => raw)

instance clock_probability (n : ℕ) : IsProbabilityMeasure (clock n) := by
  unfold clock
  infer_instance

variable {n : ℕ}

def G (ω : Sample n) (x : Fin n) := ω x - center

theorem G_int (x : Fin n) : Integrable (fun ω => G ω x) (clock n) :=
  (((measurePreserving_eval (fun _ => raw) x).integrable_comp
    measurable_id.aestronglyMeasurable).mpr raw_integrable).sub (integrable_const _)

theorem G_zero (x : Fin n) : (∫ ω, G ω x ∂clock n) = 0 := by
  have he := measurePreserving_eval (fun _ => raw) x
  have hi : Integrable (fun ω => ω x) (clock n) := (he.integrable_comp measurable_id.aestronglyMeasurable).mpr raw_integrable
  have h : (∫ ω, ω x ∂clock n) = center := by
    change (∫ ω, id (Function.eval x ω) ∂clock n) = _
    rw [← integral_map he.measurable.aemeasurable measurable_id.aestronglyMeasurable,clock,he.map_eq]
    rfl
  unfold G
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,h,sub_self]

theorem continuous_best (q : Law (Fin n)) : Continuous (best q) :=
  Continuous.finset_sup'_apply (f := fun x (ω : Sample n) => Real.log (q.mass x) + ω x)
    (active_ne q) (fun x _ => continuous_const.add (continuous_apply x))

/-- The distribution of the maximum is unchanged, also for laws with zeros. -/
theorem best_map (q : Law (Fin n)) : (clock n).map (best q) = raw := by
  refine Measure.ext_of_Iic _ _ fun t => ?_
  let S := fun i => if 0 < q.mass i then Set.Iic (t - Real.log (q.mass i)) else Set.univ
  have hp : (best q) ⁻¹' Set.Iic t = Set.univ.pi S := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_Iic,best,Finset.sup'_le_iff,active,
      Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i
      by_cases hi : 0 < q.mass i
      · rw [show S i = _ from ite_eq_left hi]
        exact Set.mem_Iic.mpr (le_sub_iff_add_le'.mpr (h i hi))
      · rw [show S i = _ from ite_eq_right hi]
        exact Set.mem_univ _
    · intro h i hi
      have he := h i
      rw [show S i = _ from ite_eq_left hi] at he
      exact le_sub_iff_add_le'.mp (Set.mem_Iic.mp he)
  have hi (i) : raw (S i) = ENNReal.ofReal (Real.exp (q.mass i * -Real.exp (-t))) := by
    rcases (q.nonneg i).eq_or_lt with hz|hpos
    · simp [S,← hz]
    rw [show S i = _ from ite_eq_left hpos,raw_cdf,neg_sub,Real.exp_sub,Real.exp_log hpos,
      Real.exp_neg t,div_eq_mul_inv,mul_neg]
  rw [Measure.map_apply (continuous_best q).measurable measurableSet_Iic,hp,clock,
    Measure.pi_pi,raw_cdf]
  simp only [hi]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum,← Finset.sum_mul,q.total,one_mul]

theorem best_preserving (q : Law (Fin n)) : MeasurePreserving (best q) (clock n) raw :=
  ⟨(continuous_best _).measurable,best_map q⟩

theorem centered_best (q : Law (Fin n)) (ω : Sample n) :
    best q (G ω) = best q ω - center := by
  rw [sub_eq_add_neg,best,best,Finset.sup'_add]
  exact Finset.sup'_congr _ rfl fun _ _ => by unfold G; ring

theorem best_integrable (q : Law (Fin n)) :
    Integrable (fun ω => best q (G ω)) (clock n) := by
  simp only [centered_best]
  exact (((best_preserving q).integrable_comp measurable_id.aestronglyMeasurable).mpr
    raw_integrable).sub (integrable_const _)

theorem best_zero (q : Law (Fin n)) : (∫ ω, best q (G ω) ∂clock n) = 0 := by
  have he : (∫ ω, best q ω ∂clock n) = center := by
    change (∫ ω, id (best q ω) ∂clock n) = _
    rw [← integral_map (continuous_best q).measurable.aemeasurable
      measurable_id.aestronglyMeasurable,best_map]
    rfl
  have hi : Integrable (best q) (clock n) :=
    ((best_preserving q).integrable_comp measurable_id.aestronglyMeasurable).mpr raw_integrable
  simp only [centered_best]
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,he,sub_self]

end DualClock
