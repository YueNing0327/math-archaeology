/-
SPDX-License-Identifier: Apache-2.0
The structural condition on the switch is independent of the probabilities:
every proper mixture of direct and special bits permutes the words.
-/
import Biases

open Finset Function
noncomputable section
namespace CubeTest

variable {J I : Type} [Fintype J] [Fintype I]

def splice (f v : I → J → Bool) (d : J → Bool) (i : I) (j : J) : Bool :=
  if d j then v i j else f i j

structure Gate (f : I ≃ (J → Bool)) (v : I → J → Bool) : Prop where
  size : ∀ w, ((univ.filter fun i => v i = w).card : ℤ) = 1 + parity w
  antipodal : ∀ i, v (f.symm fun j => !(f i j)) = v i
  proper : ∀ d, (∃ j, d j = false) → Bijective (splice f v d)

namespace Replacement
variable [DecidableEq J] [DecidableEq I] {X Y : J → Type}
  [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] {R : Replacement I X Y}
  (C : R.Coding) (D : R.Reading)

omit [DecidableEq J] [DecidableEq I] [Fintype J] in
theorem Reading.block_old (j : J) (w : Bool) :
    ∃ b, R.B j b = block D.code j w := by
  obtain ⟨b,hb⟩ := D.onto j w
  exact ⟨b,by ext i; rw [D.reads,in_block,hb]⟩

omit [DecidableEq J] in
theorem Coding.block_new (j : J) (w : Bool) : ∃ a, R.S j a = block C.v j w := by
  obtain ⟨x,hx,_⟩ := C.face (fun _ => w)
  exact ⟨x j,C.location hx j⟩

theorem Coding.antipodal (o : R.Once) (i : I) :
    C.v (D.code.symm fun j => !(D.code i j)) = C.v i := by
  obtain ⟨u,h,e⟩ := C.mate i
  have eq : D.code u = fun j => !(D.code i j) := by
    ext j
    have a := C.opposite_bits D o e h j
    cases cu : D.code u j <;> cases ci : D.code i j <;>
      simp [cu,ci] at a <;> rfl
  rw [← eq, D.code.symm_apply_apply, e]

/-- Extract the proper-face bijections directly from the original mixed
sample condition. The word v(i) is the switch evaluated at the code f(i). -/
theorem Coding.gate (full : R.Proper) : Gate D.code C.v := by
  refine ⟨C.group_size, C.antipodal D full.once, ?_⟩
  intro d first
  have unique (w : J → Bool) : ∃! i, splice D.code C.v d i = w := by
    let T := fun j => if d j then block C.v j (w j) else block D.code j (w j)
    have legal (j : J) : (∃ a, R.S j a = T j) ∨ ∃ b, R.B j b = T j := by
      unfold T
      split
      · exact Or.inl (C.block_new _ _)
      · exact Or.inr (D.block_old _ _)
    have old : ∃ j b, R.B j b = T j := by
      obtain ⟨j,hj⟩ := first
      exact ⟨j,by simpa only [T,hj,Bool.false_eq_true,ite_false] using D.block_old j (w j)⟩
    have hit (i : I) : (∀ j, i ∈ T j) ↔ splice D.code C.v d i = w := by
      rw [funext_iff]
      apply forall_congr'
      intro j
      unfold T splice
      split <;> exact in_block _ _ _ _
    obtain ⟨i,hi,u⟩ := full T legal old
    exact ⟨i,(hit i).mp hi,fun z hz => u z ((hit z).mpr hz)⟩
  exact ⟨fun i z e => (unique _).unique e rfl,fun w => (unique w).exists⟩

end Replacement

open Replacement

omit [Fintype J] in
theorem singleton_iff (T : J → Finset I)
    [DecidablePred fun i => ∀ j, i ∈ T j] :
    (univ.filter fun i => ∀ j, i ∈ T j).card = 1 ↔ ∃! i, ∀ j, i ∈ T j := by
  constructor
  · intro e
    obtain ⟨i,hi⟩ := card_eq_one.mp e
    have t (u : I) : (∀ j, u ∈ T j) ↔ u = i := by
      rw [← mem_singleton, ← hi, mem_filter, and_iff_right (mem_univ _)]
    exact ⟨i,(t i).mpr rfl,fun u => (t u).mp⟩
  · rintro ⟨i,h,u⟩
    refine card_eq_one.mpr ⟨i,?_⟩
    ext z
    rw [mem_filter,and_iff_right (mem_univ _),mem_singleton]
    exact ⟨u z,fun e => e.symm ▸ h⟩

theorem Gate.failure_iff [DecidableEq I] {f : I ≃ (J → Bool)} {v : I → J → Bool}
    (g : Gate f v) (d w : J → Bool) :
    (univ.filter fun i => ∀ j, i ∈ block (splice f v d) j (w j)).card ≠ 1 ↔
    ∀ j, d j = true := by
  have e : (univ.filter fun i => ∀ j, i ∈ block (splice f v d) j (w j)) =
      univ.filter fun i => splice f v d i = w := by ext i; simp [in_block,funext_iff]
  constructor
  · intro h j
    by_contra q
    apply h
    rw [singleton_iff]
    simp only [in_block, ← funext_iff]
    exact (g.proper d ⟨j,Bool.eq_false_iff.mpr q⟩).existsUnique w
  · intro h t
    rw [e,show splice f v d = v by ext; simp [splice,h]] at t
    have p := g.size w
    rcases parity_unit w with a|a <;> omega

end CubeTest
