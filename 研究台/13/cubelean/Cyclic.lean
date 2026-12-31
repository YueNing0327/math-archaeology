/-
SPDX-License-Identifier: Apache-2.0
Cyclic XOR over an arbitrary finite nonempty coordinate type. A direct read
on one axis propagates equality around the ring; in its absence a global
bit flip prevents any singleton fiber.
-/
import RawObstruction
import Mathlib.Logic.Equiv.Fin.Rotate

open Finset Function
noncomputable section
namespace CubeTest

namespace Cyclic
variable {J : Type} [Fintype J]

def next (j : J) : J :=
  (Fintype.equivFin J).symm (finRotate _ (Fintype.equivFin J j))

theorem propagate (Q : J → Prop) (a : J) (ha : Q a)
    (back : ∀ j, Q (next j) → Q j) (j : J) : Q j := by
  let e := Fintype.equivFin J
  have : NeZero (Fintype.card J) := ⟨(Fintype.card_pos_iff.mpr ⟨a⟩).ne'⟩
  have move (n : ℕ) : Q (e.symm ((finRotate _)^[n] (e j))) → Q j := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      apply ih
      apply back
      rw [iterate_succ',comp_apply] at t
      simpa [next,e] using t
  apply move (e a - e j).val
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel,e.symm_apply_apply]
  exact ha

def read (j : J) (d : Bool) (x : J → Bool) : Bool :=
  if d then x (next j) ^^ x j else x j

def mixed (d : J → Bool) (x : J → Bool) : J → Bool :=
  fun j => read j (d j) x

theorem mixed_bijective (d : J → Bool) (a : J) (ha : d a = false) :
    Bijective (mixed d) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y h
  have z (j : J) : read j (d j) x = read j (d j) y := congrFun h j
  apply funext
  apply propagate (fun j => x j = y j) a
  · simpa [read,ha] using z a
  · intro j eq
    have r := z j
    simp only [read,eq] at r
    split at r
    · exact Bool.xor_right_inj.mp r
    · exact r

theorem no_singleton [Nonempty J] (w : J → Bool) :
    ¬ ∃! x, mixed (fun _ => true) x = w := by
  rintro ⟨x,hx,u⟩
  have e : mixed (fun _ => true) (fun j => !(x j)) = mixed (fun _ => true) x := by
    ext j
    simp [mixed, read]
  have t := congrFun (u _ (e.trans hx)) (Classical.arbitrary J)
  exact (Bool.not_eq_self _).mp t

end Cyclic
end CubeTest
