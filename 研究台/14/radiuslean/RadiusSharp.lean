/-
SPDX-License-Identifier: Apache-2.0
At β = 1/9 the window cannot be shortened. A nearest-multiple argument
rules out a square equal to minus one modulo three without listing residues.
-/
import RadiusPhase

noncomputable section
namespace RadiusPhase

theorem square_obstruction (j d : ℤ) : 9*d - j^2 ≠ 1 := by
  intro h
  let k := (j+1)/3
  let r := j-3*k
  have b : -1 ≤ r ∧ r ≤ 1 := by unfold r k; omega
  have c : 1 ≤ 1 + r^2 := le_add_of_nonneg_right (sq_nonneg _)
  have u : 1 + r^2 ≤ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr b.1)]
  have e : 1 + r^2 = 3*(3*d - 2*j*k + 3*k^2) := by
    unfold r
    linarith only [h]
  omega

/-- All positive offsets at this rational point, not just those of the seed. -/
theorem minimum_ninth {j d : ℕ} (p : 0 < gap (1/9) j d) :
    2/9 ≤ gap (1/9) j d := by
  unfold gap at *
  have s : (0:ℤ) < 9*(d:ℤ) - (j:ℤ)^2 := by
    have b : (0:ℝ) < 9*(d:ℝ) - (j:ℝ)^2 := by linarith only [p]
    exact_mod_cast b
  have ne := square_obstruction j d
  have q : (2:ℤ) ≤ 9*(d:ℤ) - (j:ℤ)^2 := by omega
  have r : (2:ℝ) ≤ 9*(d:ℝ) - (j:ℝ)^2 := by exact_mod_cast q
  linarith only [r]

theorem sharp_ninth : phase (1/9) = 2/9 := by
  have e := phase_bounds (β:=1/9) (by norm_num) (by norm_num)
  exact (e.2.trans (min_le_left _ _)).antisymm (minimum_ninth e.1)

/-- An intercept C of a uniform affine envelope C - 10β must be at least 4/3.
    The witness indices in the premise are completely unrestricted. -/
theorem best_intercept {C : ℝ}
    (works : ∀ β : ℝ, 1/10 < β → β < 1/8 →
      ∃ j d : ℕ, 0 < gap β j d ∧ gap β j d ≤ C-10*β) : 4/3 ≤ C := by
  obtain ⟨j,d,p,h⟩ := works (1/9) (by norm_num) (by norm_num)
  linarith only [minimum_ninth p,h]

theorem best_constant {C : ℝ}
    (works : ∀ β : ℝ, 1/10 < β → β < 1/8 →
      ∃ j d : ℕ, 0 < gap β j d ∧ gap β j d ≤ C) : 2/9 ≤ C := by
  obtain ⟨j,d,p,h⟩ := works (1/9) (by norm_num) (by norm_num)
  exact (minimum_ninth p).trans h

end RadiusPhase
