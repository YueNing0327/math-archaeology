import JointEntropy.SiteDefs

/-! Exact row scales when a new free coordinate reaches u. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ} {p t : ℝ} {c : Pt (d+1)}

theorem zero (p : ℝ) (m : ℕ) : claim 0 m p := by
  intro a _ E t _
  have hg : base p a t = 1 := by
    simp [base,gMean,disc,powerSum,measureReal_def,unit_volume]
  simp only [debit,hg,one_mul,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold totalArea money
  refine le_of_eq (congrArg (fun f => weightSum f E) ?_)
  funext x
  have hb : productBox x t = unit 0 := by ext u; simp [productBox, unit]
  simp [mass,hb,rootCost,powerSum,measureReal_def,unit_volume]

def lower (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (t : ℝ) : Pt d :=
  fun j => c (k.succAbove j)/(1+c k*t^p)

theorem lower_nonneg (p : ℝ) (hc : 0≤c) (k : Fin (d+1)) (ht : 0≤t) :
    0 ≤ lower p c k t :=
  fun _ => div_nonneg (hc _) (add_nonneg zero_le_one (mul_nonneg (hc _) (Real.rpow_nonneg ht p)))

theorem lower_eq (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1)) (t : ℝ) :
    coeffs p (lower p c k t) t = merged (coeffs p c t) k := by
  funext j
  unfold coeffs lower merged
  ring

theorem lower_root (p : ℝ) (hc : 0≤c) (k : Fin (d+1)) (ht : 0≤t) (y : Pt d) :
    rootCost p c 1 (k.insertNth t y) =
      boost p (coeffs p c t) k * rootCost p (lower p c k t) 1 y := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hc k) (Real.rpow_nonneg ht p))
  have h := add_nonneg zero_le_one (powerSum_nonneg p (lower_nonneg p hc k ht) y)
  rw [rootCost,rootCost,Real.one_rpow,boost,coeffs,← Real.mul_rpow hp.le h,powerSum_insert,
    abs_of_nonneg ht, mul_add, mul_one, powerSum, Finset.mul_sum]
  congr 1
  rw [← add_assoc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [lower]
  field_simp

theorem money_mul (E : Set (Cell d m)) (w : Pt d → ℝ) (L t : ℝ) :
    money E (fun y => L*w y) t = L*money E w t := by
  simp only [money,weightSum_eq,integral_const_mul, Finset.mul_sum]

end JointEntropy.Grid.Site
