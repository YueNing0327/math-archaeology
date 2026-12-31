/-
SPDX-License-Identifier: Apache-2.0
Finite probability laws, shared random tables and the logarithmic score.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace RankRead

@[ext] structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def E (p : Law A) (f : A → ℝ) := ∑ x, p.mass x * f x

theorem E_const (p : Law A) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_add (p : Law A) (f g : A → ℝ) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (p : Law A) (f g : A → ℝ) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.E (fun x => c * f x) = c * p.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sum (p : Law A) {ι : Type} (s : Finset ι) (f : ι → A → ℝ) :
    p.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.E (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem E_comm (p : Law A) (q : Law B) (f : A → B → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem E_congr (p : Law A) {f g : A → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg p.E (funext h)

theorem E_mono (p : Law A) {f g : A → ℝ}
    (h : ∀ x, 0 < p.mass x → f x ≤ g x) : p.E f ≤ p.E g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hz|hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem E_pos (p : Law A) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x)
    {x : A} (hx : 0 < p.mass x) (hfx : 0 < f x) : 0 < p.E f :=
  lt_of_lt_of_le (mul_pos hx hfx)
    (single_le_sum (fun a _ => mul_nonneg (p.nonneg a) (hf a)) (mem_univ x))

theorem E_indicator [DecidableEq A] (p : Law A) (x : A) :
    p.E (fun a => if a = x then 1 else 0) = p.mass x := by
  simp [E]

theorem by_E {p q : Law A} (h : ∀ f, p.E f = q.E f) : p = q := by
  classical
  ext x
  rw [← E_indicator p x, ← E_indicator q x, h]

def mix (p : Law A) (q : A → Law B) : Law B where
  mass y := p.E fun x => (q x).mass y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((q x).nonneg y)
  total := by
    rw [← E_sum p univ (fun y x => (q x).mass y)]
    simp only [total, E_const]

theorem E_mix (p : Law A) (q : A → Law B) (f : B → ℝ) :
    (p.mix q).E f = p.E (fun x => (q x).E f) := by
  simp only [E, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem mix_pos {p : Law A} {q : A → Law B} {x : A} {y : B}
    (hx : 0 < p.mass x) (hy : 0 < (q x).mass y) : 0 < (p.mix q).mass y :=
  E_pos p (f := fun a => (q a).mass y) (fun a => (q a).nonneg y) hx hy

def push [DecidableEq B] (p : Law A) (g : A → B) : Law B where
  mass y := p.E (fun x => if g x = y then 1 else 0)
  nonneg y := sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (by dsimp only; split <;> simp)
  total := by
    rw [← E_sum p univ (fun y x => if g x = y then 1 else 0)]
    simp only [sum_ite_eq, mem_univ, ite_true, E_const]

theorem E_push [DecidableEq B] (p : Law A) (g : A → B) (f : B → ℝ) :
    (p.push g).E f = p.E (fun x => f (g x)) := by
  simp only [E, push, sum_mul]
  rw [sum_comm]
  simp

theorem push_pos [DecidableEq B] {p : Law A} (g : A → B) {x : A}
    (hx : 0 < p.mass x) : 0 < (p.push g).mass (g x) := by
  apply E_pos p (f := fun a => if g a = g x then 1 else 0) _ hx
  · simp
  · intro a
    split <;> simp

theorem push_comp [DecidableEq B] [DecidableEq C] (p : Law A) (g : A → B) (f : B → C) :
    (p.push g).push f = p.push (fun x => f (g x)) := by
  apply by_E
  intro h
  rw [E_push, E_push, E_push]

theorem push_perm [DecidableEq A] (p : Law A) (e : Equiv.Perm A) (x : A) :
    (p.push e).mass (e x) = p.mass x := by
  change p.E (fun z => if e z = e x then 1 else 0) = _
  simp only [EmbeddingLike.apply_eq_iff_eq, E_indicator]

def pair (p : Law A) (q : Law B) : Law (A × B) where
  mass t := p.mass t.1 * q.mass t.2
  nonneg t := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, total, mul_one]

theorem E_pair (p : Law A) (q : Law B) (f : A × B → ℝ) :
    (p.pair q).E f = p.E (fun x => q.E (fun y => f (x,y))) := by
  simp only [E, pair, Fintype.sum_prod_type, mul_assoc, mul_sum]

/-- A table drawn once, independently of the record to be read. -/
def table [DecidableEq A] (p : A → Law B) : Law (A → B) where
  mass l := ∏ c, (p c).mass (l c)
  nonneg l := prod_nonneg fun c _ => (p c).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun c x => (p c).mass x)]
    simp only [total, prod_const_one]

theorem E_table [DecidableEq A] (p : A → Law B) (c : A) (f : B → ℝ) :
    (table p).E (fun l => f (l c)) = (p c).E f := by
  let g := fun a x => (p a).mass x * (if a = c then f x else 1)
  calc
    _ = ∑ l : A → B, ∏ a, g a (l a) := by
      refine sum_congr rfl fun l _ => ?_
      simp only [table, g, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ a, ∑ x, g a x := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [prod_eq_single c]
      · simp only [g, ite_true, E]
      · intro a _ h
        simp only [g, ite_eq_right h, mul_one, total]
      · simp

def flat (A : Type) [Fintype A] [Nonempty A] : Law A where
  mass _ := 1 / (Fintype.card A : ℝ)
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel (by positivity)]

theorem E_perm [Nonempty A] (e : Equiv.Perm A) (f : A → ℝ) :
    (flat A).E (fun x => f (e x)) = (flat A).E f := by
  simp only [flat, E, ← mul_sum, Equiv.sum_comp e f]

theorem flat_of_equal {p : Law A} [Nonempty A] (h : ∀ x y, p.mass x = p.mass y) :
    p = flat A := by
  ext x
  have ht : (Fintype.card A : ℝ) * p.mass x = 1 := by
    calc
      _ = ∑ _ : A, p.mass x := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ y, p.mass y := sum_congr rfl fun y _ => h x y
      _ = _ := p.total
  exact (eq_div_iff (by positivity : (Fintype.card A : ℝ) ≠ 0)).2 (by rw [mul_comm, ht])

def H (p : Law A) := -p.E (fun x => Real.log (p.mass x))

theorem H_nonneg (p : Law A) : 0 ≤ p.H := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro x _
  have h := (single_le_sum (fun a _ => p.nonneg a) (mem_univ x)).trans p.total.le
  exact mul_nonpos_of_nonneg_of_nonpos (p.nonneg x) (Real.log_nonpos (p.nonneg x) h)

theorem H_flat (A : Type) [Fintype A] [Nonempty A] :
    (flat A).H = Real.log (Fintype.card A) := by
  have h : (flat A).H = -(flat A).E (fun _ => Real.log (1 / (Fintype.card A : ℝ))) := rfl
  rw [h, E_const, one_div, Real.log_inv, neg_neg]

theorem H_perm [DecidableEq A] (p : Law A) (e : Equiv.Perm A) : (p.push e).H = p.H := by
  simp only [H, E_push, push_perm]

/-- The reference mass need not be normalized. This will allow a rank-dependent tilt. -/
theorem log_score (p : Law A) (t : A → ℝ) (ht : ∀ x, 0 ≤ t x)
    (hpos : ∀ x, 0 < p.mass x → 0 < t x) :
    p.E (fun x => Real.log (t x)) - p.E (fun x => Real.log (p.mass x)) ≤
      ∑ x, t x - 1 := by
  rw [← p.total, E, E, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hz|hp
  · simpa only [← hz, zero_mul, sub_zero] using ht x
  · have ht' := hpos x hp
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht' hp)) hp.le
    rwa [Real.log_div ht'.ne' hp.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at h

end Law
end RankRead
