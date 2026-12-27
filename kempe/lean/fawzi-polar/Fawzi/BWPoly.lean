import Fawzi.BWedge
import Fawzi.BWPrefix

/-! Polynomial continuation of ordered exterior sums over a (possibly noncommutative)
real algebra. Polynomial identities are checked on natural numbers using all scalar
linear functionals, never a root-count for polynomials over a ring with zero divisors. -/

open Polynomial
noncomputable section
namespace Fawzi.B

variable {A : Type*} [Ring A] [Algebra ℝ A]

private theorem scalar_projection_exists (p : Polynomial A) (l : Module.Dual ℝ A) :
    ∃ q : Polynomial ℝ, (∀ i, q.coeff i = l (p.coeff i)) ∧
      ∀ n : ℕ, q.eval (n:ℝ) = l (p.eval (n:A)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp', hep⟩ := hp
    obtain ⟨q', hq', heq⟩ := hq
    refine ⟨p'+q', ?_, ?_⟩
    · intro i
      rw [coeff_add, coeff_add, hp', hq', _root_.map_add]
    · intro n
      rw [eval_add, eval_add, hep, heq, _root_.map_add]
  | monomial i a =>
    refine ⟨monomial i (l a), ?_, ?_⟩
    · intro j
      simp only [coeff_monomial, Finsupp.single_apply]
      split <;> simp
    · intro n
      have eq (b : ℝ) : a * (algebraMap ℝ A b) = b • a := by
        rw [Algebra.smul_def, Algebra.commutes b a]
      have h := eq ((n:ℝ)^i)
      rw [_root_.map_pow, _root_.map_natCast] at h
      rw [eval_monomial, eval_monomial, h, map_smul, smul_eq_mul, mul_comm]

theorem poly_eq_of_nat_eval_eq {p q : Polynomial A}
    (h : ∀ n : ℕ, p.eval (n:A) = q.eval (n:A)) : p = q := by
  ext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  obtain ⟨s, hc, he⟩ := scalar_projection_exists (p - q) l
  have hz : s = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n,rfl⟩
    change s.IsRoot (n:ℝ)
    rw [IsRoot.def, he, eval_sub, h, sub_self, map_zero]
  rw [← coeff_sub, ← hc, hz, coeff_zero]

omit [Algebra ℝ A] in
def natEvalHom (A : Type*) [Ring A] (n : ℕ) : Polynomial A →+* A :=
  eval₂RingHom' (RingHom.id A) (n:A) (fun a => (Nat.cast_commute n a).symm)

omit [Algebra ℝ A] in
theorem natEvalHom_apply (p : Polynomial A) (n : ℕ) :
    natEvalHom A n p = p.eval (n:A) := rfl

omit [Algebra ℝ A] in
theorem poly_nat_eval_mul (p q : Polynomial A) (n : ℕ) :
    (p*q).eval (n:A) = p.eval (n:A) * q.eval (n:A) :=
  _root_.map_mul (natEvalHom A n) p q

omit [Algebra ℝ A] in
theorem poly_nat_eval_pow (p : Polynomial A) (n k : ℕ) :
    (p^k).eval (n:A) = p.eval (n:A) ^ k :=
  _root_.map_pow (natEvalHom A n) p k

omit [Algebra ℝ A] in
theorem poly_nat_eval_comp (p q : Polynomial A) (n : ℕ) :
    (p.comp q).eval (n:A) = p.eval (q.eval (n:A)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [add_comp, eval_add, hp, hr, eval_add]
  | monomial i a => rw [monomial_comp, eval_C_mul, poly_nat_eval_pow, eval_monomial]

def wedgePoly (v : Polynomial A) : ℕ → Polynomial A
  | 0 => 1
  | k + 1 => wedgePrefix (wedgePoly v k * v)

@[simp] theorem wedgePoly_zero (v : Polynomial A) : wedgePoly v 0 = 1 := rfl

theorem wedgePoly_eval (v : Polynomial A) (n k : ℕ) :
    (wedgePoly v k).eval (n:A) = wedgeSum (fun i : ℕ => v.eval (i:A)) n k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [wedgePoly, wedgePrefix_eval]
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, poly_nat_eval_mul, ih, wedgeSum_succ_succ]

theorem wedgePoly_succ (v : Polynomial A) (k : ℕ) :
    (wedgePoly v (k+1)).comp (X+1) = wedgePoly v (k+1) + wedgePoly v k * v := by
  apply poly_eq_of_nat_eval_eq
  intro n
  rw [poly_nat_eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_succ,
    eval_add, poly_nat_eval_mul, wedgePoly_eval, wedgePoly_eval, wedgePoly_eval,
    wedgeSum_succ_succ]

variable (v : Polynomial A)
    (h : ∀ i j : ℕ, v.eval (i:A) * v.eval (j:A) = -(v.eval (j:A) * v.eval (i:A)))
    (h0 : ∀ i : ℕ, v.eval (i:A) * v.eval (i:A) = 0)
include h h0

theorem wedgePoly_odd (t : ℕ) :
    wedgePoly v (2*t+1) = wedgePoly v (2*t) * wedgePoly v 1 := by
  apply poly_eq_of_nat_eval_eq
  intro n
  rw [poly_nat_eval_mul, wedgePoly_eval, wedgePoly_eval, wedgePoly_eval]
  exact wedgeSum_odd _ h h0 n t

theorem wedgePoly_even (t : ℕ) :
    t.factorial • wedgePoly v (2*t) = wedgePoly v 2 ^ t := by
  apply poly_eq_of_nat_eval_eq
  intro n
  rw [eval_smul, poly_nat_eval_pow, wedgePoly_eval, wedgePoly_eval]
  exact wedgeSum_even _ h h0 n t

omit h in
theorem wedgePoly_reverse (k : ℕ) :
    wedgePoly v (k+1) = (wedgePoly v (k+1)).comp (X+1) -
      (wedgePoly v k).comp (X+1) * v := by
  have hz : v * v = 0 := by
    apply poly_eq_of_nat_eval_eq
    intro n
    rw [poly_nat_eval_mul, h0, eval_zero]
  cases k with
  | zero => rw [wedgePoly_succ, wedgePoly_zero, one_comp, add_sub_cancel_right]
  | succ k =>
    rw [wedgePoly_succ, wedgePoly_succ, add_mul, mul_assoc, hz, mul_zero, add_zero,
      add_sub_cancel_right]

end Fawzi.B
