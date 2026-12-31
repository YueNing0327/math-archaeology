/-
SPDX-License-Identifier: Apache-2.0
Sharp examples over every finite field, with any positive replication count.
-/
import PairDesign
import Mathlib.Data.Fintype.Option

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {K J : Type*} [Field K]

/-- None is the vertical column, some a the linear coordinate y+a x. -/
def coordinate : Option K → K × K → K
  | none, p => p.1
  | some a, p => p.2 + a * p.1

theorem coordinate_onto (d : Option K) : Function.Surjective (coordinate d) := by
  intro z
  cases d with
  | none => exact ⟨(z,0),rfl⟩
  | some a => exact ⟨(0,z),by simp [coordinate]⟩

lemma vertical_unique (a : K) (p q : K × K) (hx : p.1 = q.1)
    (hy : p.2 + a*p.1 = q.2 + a*q.1) : p = q := by
  rw [hx] at hy
  exact Prod.ext hx (add_right_cancel hy)

theorem orthogonal {d e : Option K} (ne : d ≠ e) :
    Function.Injective (joint (coordinate d) (coordinate e)) := by
  intro p q agree
  obtain ⟨h,k⟩ := joint_eq.mp agree
  cases d with
  | none =>
    cases e with
    | none => exact False.elim (ne rfl)
    | some b => exact vertical_unique b p q h k
  | some a =>
    cases e with
    | none => exact vertical_unique a p q k h
    | some b =>
      have ab : a ≠ b := fun eq => ne (congrArg some eq)
      change p.2 + a*p.1 = q.2 + a*q.1 at h
      change p.2 + b*p.1 = q.2 + b*q.1 at k
      have z : (a-b) * (p.1-q.1) = 0 := by
        calc
          _ = (p.2+a*p.1 - (q.2+a*q.1)) - (p.2+b*p.1 - (q.2+b*q.1)) := by ring
          _ = 0 := by rw [h,k,sub_self,sub_self,sub_self]
      exact vertical_unique a p q
        (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ab))) h

variable (K J) [Fintype K] [Fintype J]

def affine (i : Option K × J) (p : K × K) : K := coordinate i.1 p

omit [Fintype J] in
lemma affine_partitions (i j : Option K × J) :
    partition (affine K J) i = partition (affine K J) j ↔ i.1 = j.1 := by
  constructor
  · intro e
    by_contra ne
    have inj : Function.Injective (coordinate i.1) := by
      intro p q h
      have k := (same_partition (affine K J) e q p).mp h
      exact orthogonal ne (joint_eq.mpr ⟨h,k⟩)
    have cap := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod] at cap
    have n := Fintype.one_lt_card (α:=K)
    exact (not_le.mpr (by simpa using Nat.mul_lt_mul_of_pos_left n (Fintype.card_pos (α:=K)))) cap
  · intro e
    change block (coordinate i.1) = block (coordinate j.1)
    rw [e]

theorem affine_repeated : Repeated (affine K J) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold occupied count affine
    rw [image_univ_of_surjective (coordinate_onto i.1),card_univ]
  · intro i j diff
    exact orthogonal (fun h => diff ((affine_partitions K J i j).mpr h))
  · intro i
    have eq : block (partition (affine K J)) i = univ.image (fun j : J => (i.1,j)) := by
      ext p
      rw [mem_block,affine_partitions]
      constructor
      · intro e
        exact mem_image.mpr ⟨p.2,mem_univ _,Prod.ext e.symm rfl⟩
      · intro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        rfl
    have inj : Function.Injective (fun j : J => (i.1,j)) :=
      fun _ _ e => congrArg Prod.snd e
    unfold mass count
    rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_option,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)]

/-- Sharpness for s = (r+1)|J|. The same construction works for all finite fields. -/
theorem affine_sharp [Nonempty J] :
    meanDefect (affine K J) =
      count K * (count K-1) * (count (Option K × J)-count K-1) /
        ((count K+1)*(count (Option K × J)-1)) := by
  have hs : 1 < count (Option K × J) := by
    apply Nat.one_lt_cast.mpr
    rw [Fintype.card_prod,Fintype.card_option]
    exact lt_of_lt_of_le (by have := Fintype.one_lt_card (α:=K); omega)
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  exact repeated_mean _ hs (by rw [Fintype.card_prod,sq]) (affine_repeated K J)

end PairDefect
