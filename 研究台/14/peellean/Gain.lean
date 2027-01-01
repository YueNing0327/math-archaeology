/-
SPDX-License-Identifier: Apache-2.0
A computable improvement certificate, not just a differential obstruction.
A finite move costs at most the row chi-square term. The column contribution
to KL is nonnegative and may be discarded.
-/
import Variations

open Finset
noncomputable section
namespace Peel

theorem chi_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    term a b ≤ a-b + (a-b)^2 / b := by
  rcases ha.eq_or_lt with z|p
  · rw [← z,term_zero]
    field_simp
    linarith
  have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p hb)) ha
  rw [Real.log_div p.ne' hb.ne'] at t
  apply t.trans
  apply le_of_eq
  field_simp
  ring

theorem cell_gain {x z t : ℝ} (x0 : 0 ≤ x) (xz : x ≤ z) (xt : 0 ≤ x+t)
    (live : t ≠ 0 → 0 < x) :
    t * (Real.log z - Real.log x) - t^2/x ≤
      ((z+t)*Real.log (z+t) - z*Real.log z) -
      ((x+t)*Real.log (x+t) - x*Real.log x) := by
  by_cases h : t = 0
  · simp [h]
  have p := live h
  have a := chi_upper xt p
  have b := gap (show 0 ≤ z+t by linarith) (x0.trans xz) (fun _ => p.trans_le xz)
  rw [add_sub_cancel_left] at a b
  unfold term at a b
  linarith only [a,b]

def cost {A : Type} [Fintype A] (x d : A → ℝ) : ℝ := ∑ a, (d a)^2 / x a

def slope {A : Type} [Fintype A] (x z d : A → ℝ) : ℝ :=
  ∑ a, d a * (Real.log (z a) - Real.log (x a))

theorem finite_gain {A : Type} [Fintype A] (x z d : A → ℝ) (s : ℝ)
    (x0 : ∀ a, 0 ≤ x a) (xz : ∀ a, x a ≤ z a)
    (live : ∀ a, d a ≠ 0 → 0 < x a)
    (nn : ∀ a, 0 ≤ shift x d s a) :
    s * slope x z d - s^2 * cost x d ≤
      (ent (shift x d s) - ent (shift z d s)) - (ent x - ent z) := by
  have step (a : A) :=
    cell_gain (x0 a) (xz a) (nn a) (fun h => live a (right_ne_zero_of_mul h))
  have u := sum_le_sum (s := univ) fun a _ => step a
  simp only [slope,cost,ent,mul_sum,shift]
  simp only [sum_sub_distrib,mul_pow,mul_div_assoc,mul_assoc] at u
  linarith only [u]

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

theorem Fits.gain (h : B.Fits R) (i : I) (d : Cells X → ℝ)
    (zero : ∑ c, d c = 0)
    (fixed : ∀ j (g : X j → ℝ), ∑ c, d c * g (c j) = 0)
    (live : ∀ c, d c ≠ 0 → 0 < R i c)
    (s : ℝ) (nn : ∀ c, 0 ≤ shift (R i) d s c) :
    s * slope (R i) (column R) d - s^2 * cost (R i) d ≤ B.M - conditional R := by
  classical
  have xz (c : Cells X) : R i c ≤ column R c :=
    single_le_sum (fun a _ => h.nn a c) (mem_univ i)
  have t := finite_gain (R i) (column R) d s (h.nn i) xz live nn
  have v := B.le_M (h.move_fits i d zero fixed s nn)
  rw [move_conditional] at v
  rw [conditional]
  linarith only [v,t]

end Model
end Peel
