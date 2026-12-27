import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import JointEntropy.PentCreditAngle

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
def curve (p h x : ℝ) := factor p ((|x|/h)^p)
theorem curve_cont (r : Range p) (hh : 0 < h) : Continuous (curve p h) := by
  have hp := zero_lt_one.trans r.one
  have h1 : Continuous (fun x : ℝ => (|x|/h)^p) := by fun_prop (disch := positivity)
  exact (continuous_const.add (continuous_const.mul h1)).mul
    ((continuous_const.add h1).rpow_const fun x => Or.inl (by change 1+(|x|/h)^p ≠ 0; positivity))
theorem curve_area (r : Range p) (hh : 0 < h) (hs : h ≤ 0.53) :
    1 ≤ ∫ x in (0:ℝ)..1, curve p h x := by
  have hc := curve_cont r hh
  have hlow : 0.98*h ≤ ∫ x in (0:ℝ)..h, curve p h x := by
    have hd : Continuous (fun x : ℝ => 0.2/h^9*x^9) := by fun_prop
    have he := intervalIntegral.integral_mono_on (μ := volume) hh.le
      ((continuous_const (y := (1:ℝ))).sub hd |>.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (by
        intro x hx; obtain ⟨hx,hu⟩ := hx
        dsimp [curve]; rw [abs_of_nonneg hx]
        have ht := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hh.le)
          ((div_le_one hh).mpr hu) (by positivity : (0:ℝ) ≤ (9:ℕ)) (by norm_num; linarith only [r.lo])
        rw [Real.rpow_natCast,div_pow] at ht
        refine le_trans ?_ (factor_low r (Real.rpow_nonneg (div_nonneg hx hh.le) _))
        rw [div_mul_eq_mul_div,mul_div_assoc]; linarith only [ht])
    simp only [Pi.sub_apply] at he
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hd.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_pow] at he
    exact le_trans (le_of_eq (by norm_num; field_simp; ring)) he
  have hb : h ≤ 1.25*h := by linarith
  have hm := intervalIntegral.integral_mono_on (μ := volume) hb
    (intervalIntegrable_const (c := (0.87:ℝ))) (hc.intervalIntegrable _ _)
    (fun x _ => factor_mid r (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hh.le) _))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have he : 1.25*h ≤ 1 := by linarith
  have hu := intervalIntegral.integral_mono_on (μ := volume) he
    ((continuous_const (y := 0.7/h)).mul continuous_id' |>.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (by
      intro x hx
      have hn := (show 0 ≤ 1.25*h by positivity).trans hx.1
      dsimp [curve]; rw [abs_of_nonneg hn,div_mul_eq_mul_div,mul_div_assoc]
      exact factor_high r (div_nonneg hn hh.le))
  simp only [Pi.mul_apply] at hu
  rw [intervalIntegral.integral_const_mul,integral_id] at hu
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable h (1.25*h)) (hc.intervalIntegrable _ _)]
  refine le_trans ?_ (add_le_add hlow (add_le_add hm hu))
  field_simp
  nlinarith only [hs,sq_nonneg (h-0.53)]
end JointEntropy.PentCredit
