/-
SPDX-License-Identifier: Apache-2.0
Reading a row/column table as a binary incidence network.
-/
import MarkedCycle
open Finset
namespace MarkedCycle
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def tail (t h : E → V) (x : E → Bool) (e : E) := if x e then h e else t e
def head (t h : E → V) (x : E → Bool) (e : E) := if x e then t e else h e
def indicator (x : E → Bool) (e : E) : ℤ := if x e then 1 else 0
def changed (x y : E → Bool) (e : E) : ℤ := if x e = y e then 0 else 1
def touched (x y : E → Bool) : Finset E := univ.filter (fun e => x e ≠ y e)

omit [Fintype V] [DecidableEq E] in
theorem difference (t h : E → V) (x y : E → Bool) (v : V) :
    div (tail t h x) (head t h x) (changed x y) v =
    div t h (indicator y) v - div t h (indicator x) v := by
  unfold div
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases hx : x e <;> cases hy : y e <;>
    simp [tail,head,indicator,changed,hx,hy]

def Other (t h : E → V) (x : E → Bool) (S : Finset E) (d : E) (k : ℕ) : Prop :=
  ∃ y : E → Bool, y d ≠ x d ∧ touched x y ⊆ S ∧ (touched x y).card ≤ k ∧
    div t h (indicator y) = div t h (indicator x)

omit [Fintype V] [DecidableEq E] in
theorem other_iff (t h : E → V) (x : E → Bool) (S : Finset E) (d : E) (k : ℕ) :
    Other t h x S d k ↔
      ∃ f, Move (tail t h x) (head t h x) S d f ∧ (edits f).card ≤ k := by
  have eq (y) : edits (changed x y) = touched x y := by
    ext e
    by_cases hv : x e = y e <;> simp [touched,edits,changed,hv]
  constructor
  · rintro ⟨y,hd,sub,budget,bal⟩
    refine ⟨changed x y, ⟨?_, by simp [changed,Ne.symm hd], ?_⟩, by rw [eq];exact budget⟩
    · intro e
      by_cases he : x e = y e
      · left;simp [changed,he]
      · exact .inr ⟨by simp [changed,he],sub (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
    · intro v
      rw [difference,bal,sub_self]
  · rintro ⟨f,⟨a,hd,zz⟩,budget⟩
    let y := fun e => if f e = 0 then x e else !(x e)
    have eqf : changed x y = f := by
      ext e
      rcases a e with z|⟨z,_⟩ <;> cases hx : x e <;> simp [changed,y,z,hx]
    have sub : edits f ⊆ S := by
      intro e he
      exact ((a e).resolve_left (mem_filter.mp he).2).2
    refine ⟨y, by cases hx : x d <;> simp [y,hd,hx], by rw [← eq,eqf];exact sub,
            by rw [← eq,eqf];exact budget,?_⟩
    funext v
    apply sub_eq_zero.mp
    rw [← difference, eqf]
    exact zz v

theorem binary_ring (t h : E → V) (loop : ∀ e, t e ≠ h e)
    (x : E → Bool) (S : Finset E) (d : E) (k : ℕ) :
    Other t h x S d k ↔
      ∃ l, Ring (tail t h x) (head t h x) S d l ∧ l ≤ k ∧ l ≤ Fintype.card V := by
  rw [other_iff]
  apply short_flip_iff
  intro e
  cases a : x e <;> simp [tail,head,a,loop e,Ne.symm (loop e)]

section table
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def row (p : I × J) : I ⊕ J := Sum.inl p.1
def col (p : I × J) : I ⊕ J := Sum.inr p.2

def SameMargins (x y : I × J → Bool) : Prop :=
  (∀ i, ∑ j, indicator y (i,j) = ∑ j, indicator x (i,j)) ∧
  (∀ j, ∑ i, indicator y (i,j) = ∑ i, indicator x (i,j))

theorem row_div (x : I × J → Bool) (i : I) :
    div row col (indicator x) (.inl i) = ∑ j, indicator x (i,j) := by
  rw [div,Fintype.sum_prod_type,sum_comm]
  simp [row,col]

theorem col_div (x : I × J → Bool) (j : J) :
    div row col (indicator x) (.inr j) = -(∑ i, indicator x (i,j)) := by
  simp [div,Fintype.sum_prod_type,row,col]

theorem margin_iff (x y : I × J → Bool) :
    SameMargins x y ↔ div row col (indicator y) = div row col (indicator x) := by
  constructor
  · rintro ⟨r,c⟩
    funext v
    cases v with
    | inl i => rw [row_div,row_div,r]
    | inr j => rw [col_div,col_div,c]
  · intro a
    constructor
    · intro i
      simpa only [row_div] using congrFun a (.inl i)
    · intro j
      simpa only [col_div,neg_inj] using congrFun a (.inr j)

/-- A specified cell can be changed in at most k edits, while respecting all locks
and both margins, precisely when its directed ring has length at most k. -/
theorem table_iff (x : I × J → Bool) (S : Finset (I × J)) (d : I × J) (k : ℕ) :
    (∃ y : I × J → Bool, y d ≠ x d ∧ touched x y ⊆ S ∧ (touched x y).card ≤ k ∧
      SameMargins x y) ↔
      ∃ l, Ring (tail row col x) (head row col x) S d l ∧ l ≤ k ∧
        l ≤ Fintype.card I + Fintype.card J := by
  rw [← Fintype.card_sum]
  refine Iff.trans ?_ (binary_ring row col (fun e => by simp [row,col]) x S d k)
  constructor
  · rintro ⟨y,hd,sub,budget,m⟩
    exact ⟨y,hd,sub,budget,(margin_iff x y).mp m⟩
  · rintro ⟨y,hd,sub,budget,m⟩
    exact ⟨y,hd,sub,budget,(margin_iff x y).mpr m⟩
end table
end MarkedCycle
