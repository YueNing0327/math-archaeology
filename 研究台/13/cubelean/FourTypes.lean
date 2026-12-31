/-
SPDX-License-Identifier: Apache-2.0
In the equality case every fresh set outside the two parity choices is
itself a selector and hence one of the two direct choices.
-/
import BinaryMarginal

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  {R : Replacement I X Y}

def block (v : I → J → Bool) (j : J) (b : Bool) : Finset I :=
  univ.filter fun i => v i j = b

omit [DecidableEq J] [Fintype J] [DecidableEq I] in
theorem in_block (v : I → J → Bool) (j : J) (b : Bool) (i : I) :
    i ∈ block v j b ↔ v i j = b := by simp [block]

omit [DecidableEq J] [Fintype J] in
theorem other_block (v : I → J → Bool) (j : J) (b : Bool) :
    (block v j b)ᶜ = block v j (!b) := by
  ext i
  rw [mem_compl, in_block, in_block]
  cases v i j <;> cases b <;> simp

variable [Nonempty J]
theorem Tight.same_or_opposite (t : R.Tight) (x : Point X) (nz : R.err x ≠ 0)
    (j : J) (a : X j) (nu : R.err (update x j a) ≠ 0) :
    R.S j a = R.S j (x j) ∨ R.S j a = (R.S j (x j))ᶜ := by
  have alt : R.err (update x j a) = R.err x ∨ R.err (update x j a) = -R.err x := by
    have t₁ := t.unit x
    have t₂ := t.unit (update x j a)
    omega
  have local_id (i : I) (s : ℝ)
      (e : realError R.err (update x j a) = s * realError R.err x) :
      2 * bit i (R.S j a) - 1 = s * (2 * bit i (R.S j (x j)) - 1) := by
    let g := contrast (fun _ => 1) (R.H i)
    have hn : tensor g x ≠ 0 := by
      change R.sign i x ≠ 0
      rw [t.signed x nz]; exact Int.cast_ne_zero.mpr nz
    have q : tensor g (update x j a) = s * tensor g x := by
      change R.sign i _ = s * R.sign i _
      rw [t.signed _ nu, t.signed _ nz,e]
    rw [tensor_split g j] at hn
    rw [tensor_split g j, tensor_split g j x, update_self, rest_omits g j x a, ← mul_assoc] at q
    exact mul_right_cancel₀ (right_ne_zero_of_mul hn) q
  rcases alt with e|e
  · left
    ext i
    have q := local_id i 1 (by simp [realError,e])
    by_cases h : i ∈ R.S j a <;> by_cases k : i ∈ R.S j (x j) <;>
      norm_num [bit,h,k] at q <;> simp [h,k]
  · right
    ext i
    have q := local_id i (-1) (by simp [realError,e])
    by_cases h : i ∈ R.S j a <;> by_cases k : i ∈ R.S j (x j) <;>
      norm_num [bit,h,k] at q <;> simp [h,k]

namespace Coding
variable (C : R.Coding)

omit [Nonempty J] [DecidableEq J] in
theorem location {w : J → Bool} {x : Point X}
    (h : ∀ i j, i ∈ R.S j (x j) ↔ C.v i j = w j) (j : J) :
    R.S j (x j) = block C.v j (w j) := by ext i; rw [h, in_block]

theorem new_selector (t : R.Tight) (j : J) (a : X j)
    (ne : ¬ ∃ b, R.S j a = block C.v j b) : C.Selector j (R.S j a) := by
  constructor
  · intro w
    obtain ⟨x,hx,he⟩ := C.face w
    have nx : R.err x ≠ 0 := by
      rcases parity_unit w with g|g <;> omega
    have ny : R.err (update x j a) = 0 := by
      by_contra ny
      have d := t.same_or_opposite x nx j a ny
      rw [C.location hx, other_block] at d
      exact ne (d.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
    unfold err at ny
    obtain ⟨i,hi⟩ := card_eq_one.mp
      (show (R.common (update x j a)).card = 1 by omega)
    have iff' (u : I) : u ∈ R.S j a ∧ C.fits j w u ↔ u = i := by
      rw [← mem_singleton, ← hi]
      simp only [common, mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨h,v⟩ l
        by_cases d : l = j
        · subst l; rwa [update_self]
        · rw [update_of_ne d,hx]; exact v l d
      · intro g
        exact ⟨by simpa only [update_self] using g j, fun l d =>
          (hx u l).mp (by simpa only [update_of_ne d] using g l)⟩
    exact ⟨i,(iff' i).mpr rfl,fun u => (iff' u).mp⟩
  · intro l d c i u hi hu ci cu g
    obtain ⟨x,hx,_⟩ := C.face (C.v u)
    have mem (z : I) (h : z ∈ R.S j a) (k : z ∈ R.B l c)
        (r : ∀ o, o ≠ j → o ≠ l → C.v z o = C.v u o) :
        z ∈ R.returned l (update x j a) c := by
      refine mem_filter.mpr ⟨mem_univ _,k,?_⟩
      intro o ho
      by_cases w : o = j
      · subst o; rwa [update_self]
      rw [update_of_ne w,hx]
      exact r o w (mem_erase.mp ho).1
    exact card_le_one.mp (t.once l (update x j a) c).le i (mem i hi ci g)
      u (mem u hu cu (fun _ _ _ => rfl))

theorem four_types (t : R.Tight) (two : R.Twice) (D : R.Reading) (j : J) (a : X j) :
    (∃ b, R.S j a = block D.code j b) ∨ ∃ b, R.S j a = block C.v j b := by
  by_cases e : ∃ b, R.S j a = block C.v j b
  · exact Or.inr e
  left
  let b := (R.old j).available.some
  have d := dichotomy t.matched t.once (C.old_selector t.once two j b) (C.new_selector t j a e)
  have old : R.B j b = block D.code j (D.test j b) := by ext i; rw [D.reads, in_block]
  rw [old,other_block] at d
  exact d.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

end Coding
end Replacement
end CubeTest
