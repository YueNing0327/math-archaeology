/-
SPDX-License-Identifier: Apache-2.0
Scalar KL inequalities, including the zero-mass cases used by peeling.
All uses of logarithmic comparisons check absolute continuity explicitly.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Peel

def term (a b : ℝ) := a * (Real.log a - Real.log b)

def divg {A : Type} [Fintype A] (p q : A → ℝ) := ∑ a, term (p a) (q a)

def ent {A : Type} [Fintype A] (p : A → ℝ) := -∑ a, p a * Real.log (p a)

@[simp] theorem term_zero (b : ℝ) : term 0 b = 0 := by simp [term]
@[simp] theorem term_same (a : ℝ) : term a a = 0 := by simp [term]

theorem term_scale (s a b : ℝ) (h : a ≠ 0 → b ≠ 0) :
    term (s * a) (s * b) = s * term a b := by
  by_cases g : s = 0
  · simp [g]
  by_cases e : a = 0
  · simp [e]
  rw [term,term,Real.log_mul g e,Real.log_mul g (h e)]
  ring

theorem gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b) :
    a - b ≤ term a b := by
  rcases ha.eq_or_lt with e|p
  · rw [← e,term_zero]; linarith
  have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (h p) p)) ha
  rw [Real.log_div (h p).ne' p.ne', mul_sub _ (b / a), mul_div_cancel₀ _ p.ne'] at t
  unfold term
  linarith

theorem gap_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ne : a ≠ b) :
    a - b < term a b := by
  rcases ha.eq_or_lt with e|p
  · rw [← e,term_zero]; linarith
  have g : b/a ≠ 1 := fun h => ne ((div_eq_one_iff_eq p.ne').mp h).symm
  have t := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb p) g) p
  rw [Real.log_div hb.ne' p.ne', mul_sub _ (b/a), mul_div_cancel₀ _ p.ne'] at t
  unfold term
  linarith

theorem split_slope (a b : ℝ) {t : ℝ} (pt : 0 < t) (ac : 0 < a → 0 < b)
    (ha : 0 ≤ a) :
    term a b = a * Real.log t + term a (b*t) := by
  rcases ha.eq_or_lt with e|p
  · simp [← e]
  rw [term,term,Real.log_mul (ac p).ne' pt.ne']
  ring

/-- Log-sum with a common untouched piece r. -/
theorem common_logsum {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ac : 0 < a → 0 < b) : term (r+a) (r+b) ≤ term a b := by
  rcases hr.eq_or_lt with h|pr
  · simp [← h]
  let t := (r+a)/(r+b)
  have pt : 0 < t := div_pos (by linarith) (by linarith)
  have e : (r+b)*t = r+a := mul_div_cancel₀ _ (by linarith : r+b ≠ 0)
  have u := gap ha (mul_nonneg hb pt.le) (fun h => mul_pos (ac h) pt)
  have v := gap hr (mul_nonneg hr pt.le) (fun _ => mul_pos pr pt)
  have s := split_slope r r pt (fun _ => pr) hr
  rw [term_same] at s
  rw [split_slope (r+a) (r+b) pt (fun _ => by linarith) (by linarith),e,term_same,
    split_slope a b pt ac ha]
  linarith only [s,u,v,e]

theorem common_strict {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r)
    (ne : a ≠ b) : term (r+a) (r+b) < term a b := by
  let t := (r+a)/(r+b)
  have pt : 0 < t := div_pos (by linarith) (by linarith)
  have e : (r+b)*t = r+a := mul_div_cancel₀ _ (by linarith : r+b ≠ 0)
  have g : r ≠ r*t := by
    intro h
    have z := mul_left_cancel₀ hr.ne' (show r*1 = r*t by rw [mul_one]; exact h)
    rw [← z, mul_one] at e
    exact ne (by linarith)
  have u := gap ha (mul_pos hb pt).le (fun _ => mul_pos hb pt)
  have v := gap_strict hr.le (mul_pos hr pt) g
  have s := split_slope r r pt (fun _ => hr) hr.le
  rw [term_same] at s
  rw [split_slope (r+a) (r+b) pt (fun _ => by linarith) (by linarith),e,term_same,
    split_slope a b pt (fun _ => hb) ha]
  linarith only [s,u,v,e]

end Peel
