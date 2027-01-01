/-
SPDX-License-Identifier: Apache-2.0
A denominator chosen from the chi-square cost and a relative infinity norm.
The guaranteed gain is positive whenever the measured slope is nonzero.
-/
import Gain

open Finset
noncomputable section
namespace Peel

variable {A : Type} [Fintype A] (x z d : A → ℝ)

def speed (x d : A → ℝ) : ℝ := sSup (insert 0 (Set.range fun a => |d a| / x a))

def denom (x z d : A → ℝ) :=
  max (2*cost x d) (|slope x z d| * speed x d)

def stepSize (x z d : A → ℝ) := slope x z d / denom x z d

def award (x z d : A → ℝ) := slope x z d ^ 2 / (2 * denom x z d)

theorem cost_positive (nn : ∀ a, 0 ≤ x a) (live : ∀ a, d a ≠ 0 → 0 < x a)
    (ne : slope x z d ≠ 0) : 0 < cost x d := by
  obtain ⟨a,_,h⟩ := exists_ne_zero_of_sum_ne_zero ne
  have e := left_ne_zero_of_mul h
  exact sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (nn i))
    ⟨a,mem_univ _,div_pos (sq_pos_of_ne_zero e) (live a e)⟩

theorem denom_pos (nn : ∀ a, 0 ≤ x a) (live : ∀ a, d a ≠ 0 → 0 < x a)
    (ne : slope x z d ≠ 0) : 0 < denom x z d :=
  (mul_pos (by norm_num) (cost_positive x z d nn live ne)).trans_le (le_max_left _ _)

omit [Fintype A] in
theorem scalar_step {s v u : ℝ} (p : 0 < u) (h : |s| * (|v|/u) ≤ 1) :
    0 ≤ u + s*v := by
  rw [← mul_div_assoc,div_le_iff₀ p,one_mul,← abs_mul] at h
  linarith only [(abs_le.mp h).1]

theorem safe (nn : ∀ a, 0 ≤ x a) (live : ∀ a, d a ≠ 0 → 0 < x a)
    (ne : slope x z d ≠ 0) (a : A) : 0 ≤ shift x d (stepSize x z d) a := by
  by_cases e : d a = 0
  · simp [shift,e,nn]
  have r : |d a| / x a ≤ speed x d :=
    le_csSup ((Set.finite_range _).insert (0:ℝ)).bddAbove
      (Set.mem_insert_of_mem _ ⟨a,rfl⟩)
  have p := denom_pos x z d nn live ne
  apply scalar_step (live _ e)
  rw [stepSize,abs_div,abs_of_pos p,div_mul_eq_mul_div,div_le_iff₀ p,one_mul]
  exact (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans (le_max_right _ _)

theorem step_bound (nn : ∀ a, 0 ≤ x a) (live : ∀ a, d a ≠ 0 → 0 < x a)
    (ne : slope x z d ≠ 0) :
    0 < award x z d ∧ award x z d ≤
      stepSize x z d * slope x z d - stepSize x z d ^ 2 * cost x d := by
  have p := denom_pos x z d nn live ne
  unfold award stepSize
  constructor
  · exact div_pos (sq_pos_of_ne_zero ne) (by positivity)
  · have t : 2*cost x d ≤ denom x z d := le_max_left _ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg (slope x z d))]

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

theorem Fits.award_bound (h : B.Fits R) (i : I) (v : Cells X → ℝ)
    (zero : ∑ c, v c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, v c * g (c j) = 0)
    (live : ∀ c, v c ≠ 0 → 0 < R i c)
    (diff : slope (R i) (column R) v ≠ 0) :
    0 < award (R i) (column R) v ∧
    award (R i) (column R) v ≤ B.M - conditional R := by
  have g := step_bound _ _ _ (h.nn i) live diff
  exact ⟨g.1,g.2.trans (h.gain i v zero fixed live _ (safe _ _ _ (h.nn i) live diff))⟩

end Model
end Peel
