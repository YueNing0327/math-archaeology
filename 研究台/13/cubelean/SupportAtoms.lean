/-
SPDX-License-Identifier: Apache-2.0
Zero weights can be discarded without changing any finite expectation.
An event in a finite product has positive probability exactly when it has
a witness all of whose factors have positive mass.
-/
import AxisLaw

open Finset Function
noncomputable section
namespace CubeTest

structure Weights (A : Type) [Fintype A] where
  w : A → ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Weights
variable {A : Type} [Fintype A] (p : Weights A)

abbrev Atom := {a // 0 < p.w a}

theorem sum_atoms (f : A → ℝ) : (∑ a : p.Atom, p.w a.val * f a.val) =
    ∑ a, p.w a * f a := by
  rw [← sum_subtype (univ.filter fun a => 0 < p.w a)
     (p := fun a => 0 < p.w a) (by simp) (fun a => p.w a * f a)]
  refine sum_subset (filter_subset _ _) fun a _ ha => ?_
  have h : p.w a ≤ 0 := not_lt.mp fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [h.antisymm (p.nonneg a),zero_mul]

def trim : Law p.Atom where
  w a := p.w a.val
  pos a := a.property
  total := by simpa [p.total] using p.sum_atoms (fun _ => 1)

theorem trim_E (f : A → ℝ) : p.trim.E (fun a => f a.val) = ∑ a, p.w a * f a :=
  p.sum_atoms f

end Weights

variable {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]

abbrev RawAxes (X : J → Type) [∀ j, Fintype (X j)] := ∀ j, Weights (X j)

abbrev atoms (p : RawAxes X) (j : J) := (p j).Atom

def support (p : RawAxes X) : Axes (atoms p) := fun j => (p j).trim

def forgetAtoms (p : RawAxes X) (y : Point (atoms p)) : Point X := fun j => (y j).val

def mass (p : RawAxes X) (x : Point X) : ℝ := ∏ j, (p j).w (x j)

omit [DecidableEq J] in
theorem mass_pos (p : RawAxes X) (x : Point X) :
    0 < mass p x ↔ ∀ j, 0 < (p j).w (x j) := by
  constructor
  · intro h j
    exact lt_of_le_of_ne ((p j).nonneg _)
      (Ne.symm (prod_ne_zero_iff.mp h.ne' j (mem_univ j)))
  · intro h
    exact prod_pos fun j _ => h j

theorem support_E (p : RawAxes X) (f : Point X → ℝ) :
    (joint (support p)).E (fun y => f (forgetAtoms p y)) = ∑ x, mass p x * f x := by
  let T := univ.filter fun x => 0 < mass p x
  have e : (∑ x ∈ T, mass p x * f x) = ∑ x, mass p x * f x := by
    refine sum_subset (filter_subset _ _) fun x _ hx => ?_
    have nn : 0 ≤ mass p x := prod_nonneg fun j _ => (p j).nonneg _
    have q : mass p x ≤ 0 := not_lt.mp fun p => hx (mem_filter.mpr ⟨mem_univ _,p⟩)
    rw [q.antisymm nn, zero_mul]
  rw [← e]
  unfold Law.E
  apply sum_bij (fun y _ => forgetAtoms p y)
  · exact fun y _ => mem_filter.mpr ⟨mem_univ _, (mass_pos p _).mpr fun j => (y j).property⟩
  · intro u _ v _ h
    exact funext fun j => Subtype.ext (congrFun h j)
  · intro x hx
    have h := (mass_pos p x).mp (mem_filter.mp hx).2
    exact ⟨fun j => ⟨x j,h j⟩, mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem event_pos (p : RawAxes X) (E : Point X → Prop) [DecidablePred E] :
    0 < ∑ x, mass p x * (if E x then 1 else 0) ↔
      ∃ y : Point (atoms p), E (forgetAtoms p y) := by
  rw [← support_E p (fun x => if E x then 1 else 0)]
  constructor
  · intro h
    by_contra! g
    simp [g, Law.const] at h
  · rintro ⟨y,hy⟩
    exact Law.positive _ (fun _ => by split <;> norm_num) ⟨y,by simp [hy]⟩

end CubeTest
