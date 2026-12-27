import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! # B: signed homogenization of a real polar boundary equation. -/

noncomputable section
namespace Fawzi.B
open MvPolynomial

variable {ι : Type*}

def signedHomogenize (P : MvPolynomial ι ℝ) : MvPolynomial (Option ι) ℂ :=
  ∑ j ∈ Finset.range (P.totalDegree + 1), C ((-1 : ℂ) ^ j) * X none ^ (P.totalDegree - j) *
    rename some (MvPolynomial.map Complex.ofRealHom (homogeneousComponent j P))

theorem signedHomogenize_homogeneous (P : MvPolynomial ι ℝ) :
    (signedHomogenize P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ ?_
  intro j hj
  have hj' : j ≤ P.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).map Complex.ofRealHom
  have H := (isHomogeneous_C_mul_X_pow ((-1 : ℂ) ^ j) (none : Option ι)
    (P.totalDegree - j)).mul (h.rename_isHomogeneous (f := some))
  rwa [Nat.sub_add_cancel hj'] at H

theorem signedHomogenize_eval (P : MvPolynomial ι ℝ) (z : Option ι → ℂ) (hz : z none ≠ 0) :
    eval z (signedHomogenize P) =
      z none ^ P.totalDegree * eval (fun i => -z (some i) / z none)
        (MvPolynomial.map Complex.ofRealHom P) := by
  let y := fun i => -z (some i) / z none
  have hy : z none • y = (-1 : ℂ) • (z ∘ some) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, y, Function.comp_apply, neg_one_mul]
    exact mul_div_cancel₀ _ hz
  have hs := congrArg (fun p => eval y (MvPolynomial.map Complex.ofRealHom p))
    (sum_homogeneousComponent P)
  change eval z (signedHomogenize P) = z none ^ P.totalDegree *
    eval y (MvPolynomial.map Complex.ofRealHom P)
  rw [← hs]
  simp only [signedHomogenize, map_sum, map_mul, map_pow, eval_C, eval_X, eval_rename,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ P.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).map Complex.ofRealHom
  have he := h.eval_smul (z none) y
  rw [hy, h.eval_smul] at he
  rw [mul_comm ((-1 : ℂ) ^ j), mul_assoc, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj']

theorem signedHomogenize_real_eval (P : MvPolynomial ι ℝ) (z : Option ι → ℝ)
    (hz : z none ≠ 0) :
    eval (fun i => (z i : ℂ)) (signedHomogenize P) =
      ((z none : ℂ) ^ P.totalDegree * (eval (fun i => -z (some i) / z none) P : ℂ)) := by
  rw [signedHomogenize_eval P _ (Complex.ofReal_ne_zero.mpr hz)]
  congr 1
  let y := fun i => -z (some i) / z none
  have he : (fun i => -(z (some i) : ℂ) / z none) = Complex.ofRealHom ∘ y := by
    funext i
    change _ = (↑(-z (some i) / z none) : ℂ)
    simp
  rw [he, eval_map, ← eval₂_comp]
  rfl

theorem signedHomogenize_ne_zero {P : MvPolynomial ι ℝ} (hP : P ≠ 0) :
    signedHomogenize P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext
  intro x
  let z : Option ι → ℝ := fun i => i.elim 1 (fun j => -x j)
  have he := signedHomogenize_real_eval P z (by simp [z])
  rw [map_zero]
  apply Complex.ofReal_eq_zero.mp
  simpa [z, h] using he.symm

theorem signedHomogenize_totalDegree {P : MvPolynomial ι ℝ} (hP : P ≠ 0) :
    (signedHomogenize P).totalDegree = P.totalDegree :=
  (signedHomogenize_homogeneous P).totalDegree (signedHomogenize_ne_zero hP)

end Fawzi.B
