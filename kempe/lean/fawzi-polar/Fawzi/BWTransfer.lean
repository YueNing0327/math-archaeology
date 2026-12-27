import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Basic

open Polynomial

namespace Fawzi.B

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Evaluation at a central scalar is multiplicative without commutativity of A. -/
theorem eval_scalar_mul (x : ℝ) (p q : Polynomial A) :
    (p * q).eval (algebraMap ℝ A x) =
      p.eval (algebraMap ℝ A x) * q.eval (algebraMap ℝ A x) :=
  eval₂_mul_noncomm (RingHom.id A) _ fun _ => Algebra.commute_algebraMap_right x _

theorem eval_scalar_pow (x : ℝ) (p : Polynomial A) (k : ℕ) :
    (p ^ k).eval (algebraMap ℝ A x) = p.eval (algebraMap ℝ A x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, eval_scalar_mul, ih, pow_succ]

theorem eval_scalar_comp (x : ℝ) (p q : Polynomial A) :
    (p.comp q).eval (algebraMap ℝ A x) = p.eval (q.eval (algebraMap ℝ A x)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [add_comp, eval_add, hp, hr, eval_add]
  | monomial n a => rw [monomial_comp, eval_C_mul, eval_scalar_pow, eval_monomial]

/-- Applying a real linear functional after evaluation still gives a scalar polynomial. -/
theorem exists_eval_linear (p : Polynomial A) (L : A →ₗ[ℝ] ℝ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ, Q.eval x = L (p.eval (algebraMap ℝ A x)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨R, hR⟩ := hr
    exact ⟨P + R, fun x => by rw [eval_add, hP, hR, eval_add, map_add]⟩
  | monomial n a =>
    refine ⟨monomial n (L a), fun x => ?_⟩
    rw [eval_monomial, eval_monomial, ← map_pow, (Algebra.commute_algebraMap_right _ a).eq,
      ← Algebra.smul_def, L.map_smul, smul_eq_mul, mul_comm]

/-- Transfer a multiplicity lower bound along a linear functional. Only values
at natural numbers are required. In particular A can be an exterior algebra. -/
theorem transfer_root_power (p : Polynomial A) (L : A →ₗ[ℝ] ℝ) (P : Polynomial ℝ)
    (h : ∀ n : ℕ, P.eval (n : ℝ) = L (p.eval (n : A))) (a : ℝ) (k : ℕ)
    (hd : X ^ k ∣ p.comp (X + C (algebraMap ℝ A a))) :
    (X - C a) ^ k ∣ P := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨Q, hQ⟩ := exists_eval_linear r L
  refine ⟨Q.comp (X - C a), Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨n, rfl⟩
  have hval := congrArg (Polynomial.eval (algebraMap ℝ A ((n : ℝ) - a))) hr
  rw [eval_scalar_comp, eval_add, eval_X, eval_C, ← map_add, sub_add_cancel,
    map_natCast, eval_scalar_mul, eval_X_pow, ← map_pow, ← Algebra.smul_def] at hval
  change P.eval (n : ℝ) = _
  rw [h, hval, L.map_smul, smul_eq_mul, eval_mul, eval_pow, eval_comp,
    eval_sub, eval_X, eval_C, hQ]

end Fawzi.B
