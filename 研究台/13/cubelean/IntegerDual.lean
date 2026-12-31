/-
SPDX-License-Identifier: Apache-2.0
Duality for integer errors: the signed test is the error itself, not its sign.
-/
import Midpoint

open Finset Function
noncomputable section
namespace CubeTest

theorem integer_square (a : ℤ) : |(a : ℝ)| ≤ (a : ℝ)^2 := by
  by_cases h : a = 0
  · simp [h]
  have t : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  nlinarith [sq_abs (a : ℝ)]

theorem unit_error (a : ℤ) (h : (a : ℝ)^2 ≤ |(a : ℝ)|) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  have g := (integer_square a).antisymm h
  have r : |(a : ℝ)| * (|(a : ℝ)| - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, sq_abs, ← g, sub_self]
  rcases mul_eq_zero.mp r with h₀ | h₁
  · left; exact_mod_cast abs_eq_zero.mp h₀
  · right
    have t := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (sub_eq_zero.mp h₁)
    exact_mod_cast t

variable {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {I A : Type} [Fintype I] [Fintype A]

def realError (F : Point X → ℤ) (x : Point X) : ℝ := F x

theorem abs_positive (W : Axes X) (F : Point X → ℤ) (nz : ∃ x, F x ≠ 0) :
    0 < (joint W).E (fun x => |realError F x|) := by
  apply Law.positive _ fun _ => abs_nonneg _
  obtain ⟨x, hx⟩ := nz
  exact ⟨x, abs_pos.mpr (Int.cast_ne_zero.mpr hx)⟩

theorem contrast_bound {W : Axes X} {F : Point X → ℝ}
    (z : Centered W F)
    (L : A → Point X → ℝ) (o : ∀ a, ∃ j, Omits j (L a))
    (c : I → ℝ) (h : I → Factors X)
    (eqn : ∀ x, F x = (∑ a, L a x) + ∑ i, c i * tensor (h i) x)
    (d r : I → J → ℝ) (b : ∀ i j a, |2 * h i j a - d i j| ≤ r i j) :
    2 ^ Fintype.card J * (joint W).E (fun x => F x ^ 2) ≤
      (∑ i, |c i| * ∏ j, r i j) * (joint W).E (fun x => |F x|) := by
  rw [contrast_identity z L o c h eqn d, sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc, mul_comm (∏ j, r i j)]
  exact mul_le_mul_of_nonneg_left
    (corr_bound W F _ (tensor_bound (contrast (d i) (h i)) _ (b i))) (abs_nonneg _)

/-- Formula (2) with arbitrary prescribed bounding intervals on every factor.
The lower-order expression is an actual sum, not an orthogonality hypothesis. -/
theorem interval_duality (W : Axes X) (F : Point X → ℤ)
    (nz : ∃ x, F x ≠ 0) (z : Centered W (realError F))
    (L : A → Point X → ℝ) (o : ∀ a, ∃ j, Omits j (L a))
    (c : I → ℝ) (h : I → Factors X)
    (eqn : ∀ x, realError F x = (∑ a, L a x) + ∑ i, c i * tensor (h i) x)
    (lo hi : I → J → ℝ) (b : ∀ i j a, lo i j ≤ h i j a ∧ h i j a ≤ hi i j) :
    let ratio := 2 ^ Fintype.card J * (joint W).E (fun x => realError F x ^ 2) /
      (joint W).E (fun x => |realError F x|)
    2 ^ Fintype.card J ≤ ratio ∧ ratio ≤ ∑ i, |c i| * ∏ j, (hi i j - lo i j) := by
  have p := abs_positive W F nz
  constructor
  · apply (le_div_iff₀ p).mpr
    exact mul_le_mul_of_nonneg_left ((joint W).mono fun x => integer_square (F x)) (by positivity)
  · apply (div_le_iff₀ p).mpr
    exact contrast_bound z L o c h eqn (fun i j => lo i j + hi i j)
      (fun i j => hi i j - lo i j) fun i j a =>
        abs_le.mpr ⟨by linarith [(b i j a).1], by linarith [(b i j a).2]⟩

/-- Unit-interval integer-error dual. -/
theorem integer_duality (W : Axes X) (F : Point X → ℤ)
    (nz : ∃ x, F x ≠ 0) (z : Centered W (realError F))
    (L : A → Point X → ℝ) (o : ∀ a, ∃ j, Omits j (L a))
    (c : I → ℝ) (h : I → Factors X)
    (eqn : ∀ x, realError F x = (∑ a, L a x) + ∑ i, c i * tensor (h i) x)
    (b : ∀ i j a, 0 ≤ h i j a ∧ h i j a ≤ 1) :
    let ratio := 2 ^ Fintype.card J * (joint W).E (fun x => realError F x ^ 2) /
      (joint W).E (fun x => |realError F x|)
    2 ^ Fintype.card J ≤ ratio ∧ ratio ≤ ∑ i, |c i| := by
  simpa using interval_duality W F nz z L o c h eqn (fun _ _ => 0) (fun _ _ => 1) b

end CubeTest
