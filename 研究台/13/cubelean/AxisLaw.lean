/-
SPDX-License-Identifier: Apache-2.0
Finite product laws with arbitrary finite, dependent coordinate spaces.
The reweighting identity is proved by exchanging a coordinate with its copy.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Function
noncomputable section
namespace CubeTest

structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  pos : ∀ a, 0 < w a
  total : ∑ a, w a = 1

namespace Law
variable {A : Type} [Fintype A] (p : Law A)

def E (f : A → ℝ) : ℝ := ∑ a, p.w a * f a

include p in
theorem available : Nonempty A := by
  by_contra! h
  have ht := p.total
  simp at ht

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : p.E f ≤ p.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.pos a).le

theorem rigidity {f g : A → ℝ} (h : ∀ a, f a ≤ g a)
    (e : p.E g ≤ p.E f) (a : A) : f a = g a := by
  have t := (sum_eq_sum_iff_of_le
    (s := univ) (f := fun b => p.w b * f b) (g := fun b => p.w b * g b)
    (fun b _ => mul_le_mul_of_nonneg_left (h b) (p.pos b).le)).mp ((p.mono h).antisymm e)
  exact mul_left_cancel₀ (p.pos a).ne' (t a (mem_univ _))

theorem const (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem smul (r : ℝ) (f : A → ℝ) : p.E (fun a => r * f a) = r * p.E f := by
  simp only [E, mul_sum, mul_left_comm r]

theorem mul_const (f : A → ℝ) (r : ℝ) : p.E (fun a => f a * r) = p.E f * r := by
  simp only [E, sum_mul, mul_assoc]

theorem sub (f g : A → ℝ) : p.E (fun a => f a - g a) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem sum {B : Type} [Fintype B] (f : B → A → ℝ) :
    p.E (fun a => ∑ b, f b a) = ∑ b, p.E (f b) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem abs (f : A → ℝ) : |p.E f| ≤ p.E (fun a => |f a|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun a _ => by rw [abs_mul, abs_of_pos (p.pos a)]

theorem nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.E f :=
  sum_nonneg fun a _ => mul_nonneg (p.pos a).le (h a)

theorem positive {f : A → ℝ} (h : ∀ a, 0 ≤ f a) (t : ∃ a, 0 < f a) : 0 < p.E f := by
  obtain ⟨a, ha⟩ := t
  exact sum_pos' (fun b _ => mul_nonneg (p.pos b).le (h b))
    ⟨a, mem_univ _, mul_pos (p.pos a) ha⟩

end Law

variable {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]

abbrev Axes (X : J → Type) [∀ j, Fintype (X j)] := ∀ j, Law (X j)
abbrev Point (X : J → Type) := ∀ j, X j

def joint (W : Axes X) : Law (Point X) where
  w x := ∏ j, (W j).w (x j)
  pos x := prod_pos fun j _ => (W j).pos (x j)
  total := by
    rw [← Fintype.prod_sum (fun j => (W j).w)]
    simp only [Law.total, prod_const_one]

def avg (W : Axes X) (j : J) (F : Point X → ℝ) (x : Point X) : ℝ :=
  (W j).E fun a => F (update x j a)

def Omits (j : J) (G : Point X → ℝ) : Prop :=
  ∀ x a, G (update x j a) = G x

def Centered (W : Axes X) (F : Point X → ℝ) : Prop :=
  ∀ j x, avg W j F x = 0

def corr (W : Axes X) (F G : Point X → ℝ) : ℝ :=
  (joint W).E fun x => F x * G x

def exchange (j : J) (z : Point X × X j) : Point X × X j :=
  (update z.1 j z.2, z.1 j)

omit [Fintype J] [∀ j, Fintype (X j)] in
theorem exchange_twice (j : J) : Involutive (exchange (X := X) j) := by
  rintro ⟨x, a⟩
  simp [exchange]

theorem exchange_weight (W : Axes X) (j : J) (x : Point X) (a : X j) :
    (joint W).w (update x j a) * (W j).w (x j) = (joint W).w x * (W j).w a := by
  let s := univ.erase j
  have d : (∏ l ∈ s, (W l).w (update x j a l)) = ∏ l ∈ s, (W l).w (x l) := by
    apply prod_congr rfl
    intro l hl
    rw [update_of_ne (mem_erase.mp hl).1]
  change (∏ l, (W l).w (update x j a l)) * _ = (∏ l, (W l).w (x l)) * _
  rw [← prod_erase_mul _ (fun l => (W l).w (update x j a l)) (mem_univ j),
    ← prod_erase_mul _ (fun l => (W l).w (x l)) (mem_univ j), d, update_self, mul_right_comm]

theorem pull_avg (W : Axes X) (j : J) (F : Point X → ℝ) {G : Point X → ℝ}
    (h : Omits j G) : corr W (avg W j F) G = corr W F G := by
  let b : Point X × X j → ℝ := fun z =>
    (joint W).w z.1 * (W j).w z.2 * (F z.1 * G z.1)
  let e := Involutive.toPerm _ (exchange_twice (X := X) j)
  have t := Equiv.sum_comp e b
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at t
  calc
    _ = ∑ x, ∑ a, b (e (x,a)) := by
      unfold corr Law.E
      refine sum_congr rfl fun x _ => ?_
      simp only [avg, Law.E, sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change _ = (joint W).w (update x j a) * (W j).w (x j) *
        (F (update x j a) * G (update x j a))
      rw [exchange_weight, h x a]
      ring
    _ = ∑ x, ∑ a, b (x,a) := t
    _ = _ := by simp only [b, ← sum_mul, ← mul_sum, Law.total, mul_one, corr, Law.E]

theorem orthogonal {W : Axes X} {F G : Point X → ℝ} {j : J}
    (h : Centered W F) (g : Omits j G) : corr W F G = 0 := by
  rw [← pull_avg W j F g]
  simp [corr, h j, Law.const]

theorem corr_bound (W : Axes X) (F G : Point X → ℝ) {r : ℝ} (h : ∀ x, |G x| ≤ r) :
    |corr W F G| ≤ (joint W).E (fun x => |F x|) * r := by
  rw [← Law.mul_const]
  apply ((joint W).abs _).trans
  apply Law.mono
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

end CubeTest
