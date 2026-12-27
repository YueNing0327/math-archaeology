import Fawzi.BWPoly
import Fawzi.BWTransfer
import Mathlib.Algebra.Polynomial.Div

/-! Multiplicities of the ordered exterior sum. The order at zero follows
from pairing exterior factors; one step of translation loses at most one vector. -/

open Polynomial
noncomputable section
namespace Fawzi.B

variable {A : Type*} [Ring A] [Algebra ℝ A]

def translateW (a : ℝ) (p : Polynomial A) :=
  p.comp (X + C (algebraMap ℝ A a))

theorem translateW_nat (a : ℝ) (p : Polynomial A) (n : ℕ) :
    (translateW a p).eval (n:A) = p.eval (algebraMap ℝ A ((n:ℝ)+a)) := by
  rw [translateW, poly_nat_eval_comp, eval_add, eval_X, eval_C,
    _root_.map_add, _root_.map_natCast]

theorem translateW_zero (p : Polynomial A) : translateW 0 p = p := by
  simp [translateW]

theorem translateW_step (v : Polynomial A) (a : ℝ) (k : ℕ) :
    translateW (a+1) (wedgePoly v (k+1)) =
    translateW a (wedgePoly v (k+1)) + translateW a (wedgePoly v k) * translateW a v := by
  apply poly_eq_of_nat_eval_eq
  intro n
  have he := congrArg (Polynomial.eval (algebraMap ℝ A ((n:ℝ)+a))) (wedgePoly_succ v k)
  rw [eval_scalar_comp, eval_add, eval_X, eval_one, eval_add, eval_scalar_mul] at he
  rw [translateW_nat, eval_add, poly_nat_eval_mul, translateW_nat,
    translateW_nat, translateW_nat, ← add_assoc, _root_.map_add _ ((n:ℝ)+a) 1, _root_.map_one, he]

theorem translateW_back (v : Polynomial A)
    (h0 : ∀ i : ℕ, v.eval (i:A) * v.eval (i:A) = 0) (a : ℝ) (k : ℕ) :
    translateW a (wedgePoly v (k+1)) =
    translateW (a+1) (wedgePoly v (k+1)) - translateW (a+1) (wedgePoly v k) * translateW a v := by
  apply poly_eq_of_nat_eval_eq
  intro n
  have he := congrArg (Polynomial.eval (algebraMap ℝ A ((n:ℝ)+a))) (wedgePoly_reverse v h0 k)
  rw [eval_sub, eval_scalar_mul, eval_scalar_comp, eval_scalar_comp,
    eval_add, eval_X, eval_one] at he
  rw [translateW_nat, eval_sub, poly_nat_eval_mul, translateW_nat,
    translateW_nat, translateW_nat, ← add_assoc, _root_.map_add _ ((n:ℝ)+a) 1, _root_.map_one, he]

variable (v : Polynomial A)
    (h : ∀ i j : ℕ, v.eval (i:A) * v.eval (j:A) = -(v.eval (j:A) * v.eval (i:A)))
    (h0 : ∀ i : ℕ, v.eval (i:A) * v.eval (i:A) = 0)

theorem wedge_origin (k : ℕ) : X ∣ wedgePoly v (k+1) := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simpa using wedgePoly_eval v 0 (k+1)

include h h0

theorem wedge_even_order (t : ℕ) : X^t ∣ wedgePoly v (2*t) := by
  have hdiv : X ^ t ∣ t.factorial • wedgePoly v (2*t) := by
    rw [wedgePoly_even v h h0]
    obtain ⟨p, hp⟩ := wedge_origin v 1
    rw [show wedgePoly v 2 = X*p from hp, (commute_X p).mul_pow]
    exact dvd_mul_right _ _
  rw [X_pow_dvd_iff] at hdiv ⊢
  intro d hd
  have he := hdiv d hd
  change t.factorial • (wedgePoly v (2*t)).coeff d = 0 at he
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

theorem wedge_zero_order (k : ℕ) : X^((k+1)/2) ∣ wedgePoly v k := by
  let t := k/2
  have he := wedge_even_order v h h0 t
  rcases show k = 2*t ∨ k = 2*t+1 by unfold t; omega with hk | hk
  · rwa [show (k+1)/2 = t by omega, hk]
  rw [show (k+1)/2 = t+1 by omega, hk, wedgePoly_odd v h h0, pow_succ]
  obtain ⟨p, hp⟩ := he
  obtain ⟨q, hq⟩ := wedge_origin v 0
  rw [hp, show wedgePoly v 1 = X*q from hq]
  exact ⟨p*q, by rw [← mul_assoc, mul_assoc (X^t) p, ← (commute_X p).eq, ← mul_assoc, mul_assoc]⟩


theorem wedge_order (a r : ℕ) :
    X^((r-a+1)/2) ∣ translateW (a:ℝ) (wedgePoly v r) ∧
    X^((r-a+1)/2) ∣ translateW (-(a:ℝ)) (wedgePoly v r) := by
  induction a generalizing r with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero, translateW_zero, Nat.sub_zero, and_self]
      using wedge_zero_order v h h0 r
  | succ a ih =>
    cases r with
    | zero => simp
    | succ k =>
      have hdiv : (X : Polynomial A)^((k-a+1)/2) ∣ X^((k+1-a+1)/2) :=
        pow_dvd_pow _ (by omega)
      rw [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, translateW_step,
        translateW_back v h0 (-((a:ℝ)+1)), show -((a:ℝ)+1)+1 = -a by ring]
      exact ⟨dvd_add (hdiv.trans (ih (k+1)).1) (dvd_mul_of_dvd_left (ih k).1 _),
        dvd_sub (hdiv.trans (ih (k+1)).2) (dvd_mul_of_dvd_left (ih k).2 _)⟩

end Fawzi.B

