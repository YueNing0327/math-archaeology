/-
SPDX-License-Identifier: Apache-2.0
Finite coarea inequality by peeling off a positive threshold.
The indexing type, edge list and the function values are all arbitrary.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangleTransfer
noncomputable section
open Finset
open scoped Classical

variable {X K : Type*}

/-- A zero-one-valued function, with no pre-selected directions. -/
def Bit (a : X → ℝ) : Prop := ∀ x, a x = 0 ∨ a x = 1

/-- Weighted total variation on a prescribed finite list of pairs. -/
def variation (S : Finset K) (l r : K → X) (c : K → ℝ) (u : X → ℝ) : ℝ :=
  ∑ k ∈ S, c k * |u (l k) - u (r k)|

/-- Remove the smallest positive level from all positive entries.
    The binary cut and the residual have differences of the same sign. -/
theorem peel_pointwise (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxt : 0 < x → t ≤ x) (hyt : 0 < y → t ≤ y) :
    |x - y| =
      |(x - t * (if 0 < x then 1 else 0)) - (y - t * (if 0 < y then 1 else 0))| +
      t * |(if 0 < x then (1:ℝ) else 0) - (if 0 < y then (1:ℝ) else 0)| := by
  rcases hx.eq_or_lt with h|h <;> rcases hy.eq_or_lt with k|k
  · rw [← h, ← k]; simp
  · rw [← h, ite_eq_left k]
    simp [abs_of_pos k, abs_sub_comm t y, abs_of_nonneg (sub_nonneg.mpr (hyt k))]
  · rw [← k, ite_eq_left h]
    simp [abs_of_pos h, abs_of_nonneg (sub_nonneg.mpr (hxt h))]
  · rw [ite_eq_left h, ite_eq_left k]; simp

variable (G : (X → ℝ) → ℝ)
variable (S : Finset K) (l r : K → X) (c : K → ℝ)

/-- All positive layers, by strong induction on a containing support. -/
theorem layers_nonneg
    (hc : ∀ t, G (fun _ => t) = 0)
    (ha : ∀ (u v : X → ℝ) (t : ℝ), G (fun x => u x + t * v x) = G u + t * G v)
    (hb : ∀ u, Bit u → |G u| ≤ variation S l r c u)
    (s : Finset X) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hs : ∀ x, 0 < u x → x ∈ s) :
    |G u| ≤ variation S l r c u := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases h : (s.filter fun x => 0 < u x).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ u h
      obtain ⟨hp', ht⟩ := mem_filter.mp hp
      have hle (x) (hx : 0 < u x) : u p ≤ u x :=
        hmin x (mem_filter.mpr ⟨hs x hx,hx⟩)
      let a := fun x => if 0 < u x then (1:ℝ) else 0
      let f := fun x => u x - u p * a x
      have hbit : Bit a := by
        intro x
        simp only [a]
        split <;> simp
      have hf (x) : 0 ≤ f x := by
        by_cases hpos : 0 < u x
        · simpa [f,a,hpos] using sub_nonneg.mpr (hle x hpos)
        · simpa [f,a,hpos] using hu x
      have hs' (x) (hx : 0 < f x) : x ∈ s.erase p := by
        refine mem_erase.mpr ⟨?_,hs x ?_⟩
        · intro he
          subst x
          simp [f,a,ht] at hx
        · by_contra hz
          simp [f,a,hz] at hx
      have hadd : G u = G f + u p * G a := by
        rw [← ha]
        congr 1
        funext x
        exact (sub_add_cancel _ _).symm
      have hv : variation S l r c u = variation S l r c f + u p * variation S l r c a := by
        unfold variation
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun k _ => ?_)
        have hxy : |u (l k) - u (r k)| = |f (l k) - f (r k)| +
            u p * |a (l k) - a (r k)| :=
          peel_pointwise _ _ _ (hu _) (hu _) (hle _) (hle _)
        rw [hxy, mul_add, mul_left_comm (c k) (u p)]
      rw [hadd,hv]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos ht]
      exact add_le_add (ih _ (erase_ssubset hp') f hf hs')
        (mul_le_mul_of_nonneg_left (hb a hbit) ht.le)
    · have hz : u = fun _ => 0 := by
        funext x
        exact (hu x).eq_or_lt.elim Eq.symm
          (fun hpos => (h ⟨x,mem_filter.mpr ⟨hs x hpos,hpos⟩⟩).elim)
      rw [hz,hc]
      simp [variation]

/-- A bound for indicator functions extends to arbitrary real values,
    since a weighted edge length decomposes exactly on nested upper levels. -/
theorem layers [Fintype X]
    (hc : ∀ t, G (fun _ => t) = 0)
    (ha : ∀ (u v : X → ℝ) (t : ℝ), G (fun x => u x + t * v x) = G u + t * G v)
    (hb : ∀ u, Bit u → |G u| ≤ variation S l r c u)
    (u : X → ℝ) :
    |G u| ≤ variation S l r c u := by
  have hlow : ∃ m : ℝ, ∀ x, m ≤ u x := by
    by_cases h : (univ : Finset X).Nonempty
    · obtain ⟨x,_,hx⟩ := Finset.exists_min_image _ u h
      exact ⟨u x,fun y => hx y (mem_univ y)⟩
    · exact ⟨0,fun x => (h ⟨x,mem_univ x⟩).elim⟩
  obtain ⟨m,hm⟩ := hlow
  let f := fun x => u x - m
  have hf : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (hm x)
  have eq : G f = G u := by
    have he := ha u (fun _ => m) (-1)
    rw [hc, mul_zero, add_zero] at he
    simpa [f,sub_eq_add_neg] using he
  have step := layers_nonneg G S l r c hc ha hb univ f hf (fun x _ => mem_univ x)
  rw [eq] at step
  simpa only [variation,f,sub_sub_sub_cancel_right] using step

end
end RectangleTransfer
