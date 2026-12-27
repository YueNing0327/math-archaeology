import Fawzi.BWedgeDefs
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
open Polynomial
noncomputable section
namespace Fawzi.B

variable {A : Type*} [Ring A] [Algebra ℝ A]

private def sumPoly (p : ℕ) : Polynomial ℚ :=
  C (p + 1 : ℚ)⁻¹ * (Polynomial.bernoulli (p+1) - C (_root_.bernoulli (p+1)))

private theorem sumPoly_eval (p n : ℕ) :
    (sumPoly p).eval (n:ℚ) = ∑ k ∈ Finset.range n, (k:ℚ)^p := by
  rw [sumPoly, eval_C_mul, eval_sub, eval_C, ← sum_range_pow_eq_bernoulli_sub,
    inv_mul_cancel_left₀ (by positivity)]

private theorem sumPoly_degree (p : ℕ) : (sumPoly p).natDegree ≤ p+1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (by simp)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_bernoulli, ite_eq_right (not_le.mpr hi)]

private def realRat (A : Type*) [Ring A] [Algebra ℝ A] : ℚ →+* A :=
  (algebraMap ℝ A).comp (algebraMap ℚ ℝ)

private theorem sumPoly_map_eval (p n : ℕ) :
    ((sumPoly p).map (realRat A)).eval (n:A) = ∑ k ∈ Finset.range n, (k:A)^p := by
  have hh := eval₂_at_apply (p := sumPoly p) (realRat A) (n:ℚ)
  rw [sumPoly_eval, _root_.map_natCast] at hh
  simpa only [eval_map, _root_.map_sum, _root_.map_pow, _root_.map_natCast] using hh

/-- Polynomial indefinite sum, normalized to be zero at zero.
Coefficients may belong to a noncommutative real algebra. -/
def wedgePrefix (p : Polynomial A) : Polynomial A :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * ((sumPoly j).map (realRat A))

theorem wedgePrefix_eval (p : Polynomial A) (n : ℕ) :
    (wedgePrefix p).eval (n:A) = ∑ i ∈ Finset.range n, p.eval (i:A) := by
  rw [wedgePrefix, eval_finsetSum]
  simp_rw [eval_C_mul, sumPoly_map_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (eval_eq_sum_range (p := p) (i:A)).symm

theorem wedgePrefix_degree (p : Polynomial A) :
    (wedgePrefix p).natDegree ≤ p.natDegree + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j ≤ p.natDegree := by simpa using hj
  exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
    ((sumPoly_degree j).trans (Nat.succ_le_succ hj')))

end Fawzi.B
