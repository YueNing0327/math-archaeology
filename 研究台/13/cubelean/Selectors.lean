/-
SPDX-License-Identifier: Apache-2.0
Transform the mixed exact-intersection conditions into selectors on
two-element fibers. A full compatibility premise is provided as an adapter.
-/
import Words

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

/-- For every mixed family of sets with at least one old set, the
intersection has exactly one label. -/
def Proper : Prop :=
  ∀ T : J → Finset I, (∀ j, (∃ a, R.S j a = T j) ∨ ∃ b, R.B j b = T j) →
    (∃ j b, R.B j b = T j) → ∃! i, ∀ j, i ∈ T j

def Twice : Prop := ∀ j l, l ≠ j → ∀ (b : Y j) (c : Y l) (x : Point X),
  ∃! i, i ∈ R.B j b ∧ i ∈ R.B l c ∧ ∀ a, a ≠ j → a ≠ l → i ∈ R.S a (x a)

def Original : Prop := ∀ b : Point Y, ∃! i, ∀ j, i ∈ R.B j (b j)

variable {R}

theorem Proper.once (h : R.Proper) : R.Once := by
  intro j x b
  let T := update (fun l => R.S l (x l)) j (R.B j b)
  have hT : ∀ l, (∃ a, R.S l a = T l) ∨ ∃ c, R.B l c = T l := by
    intro l
    by_cases hl : l = j
    · subst l; exact Or.inr ⟨b, by simp [T]⟩
    · exact Or.inl ⟨x l, by simp [T,hl]⟩
  obtain ⟨i,hi,u⟩ := h T hT ⟨j,b,by simp [T]⟩
  refine card_eq_one.mpr ⟨i,?_⟩
  ext r
  simp only [returned, mem_filter, mem_univ, true_and, mem_erase, and_true, mem_singleton]
  constructor
  · rintro ⟨a,d⟩
    apply u
    intro l
    by_cases hl : l = j
    · subst l; simpa [T] using a
    · simpa [T,hl] using d l hl
  · rintro rfl
    exact ⟨by simpa [T] using hi j, fun l hl => by simpa [T,hl] using hi l⟩

omit [Fintype J] [DecidableEq I] [Fintype I] in
theorem Proper.twice (h : R.Proper) : R.Twice := by
  intro j l hj b c x
  let T := update (update (fun a => R.S a (x a)) j (R.B j b)) l (R.B l c)
  have hT : ∀ a, (∃ u, R.S a u = T a) ∨ ∃ v, R.B a v = T a := by
    intro a
    by_cases ea : a = l
    · subst a; exact Or.inr ⟨c, by simp [T]⟩
    by_cases eb : a = j
    · subst a; exact Or.inr ⟨b, by simp [T,hj.symm]⟩
    exact Or.inl ⟨x a, by simp [T,ea,eb]⟩
  obtain ⟨i,hi,u⟩ := h T hT ⟨l,c,by simp [T]⟩
  refine ⟨i, ⟨by simpa [T,hj.symm] using hi j, by simpa [T] using hi l,
    fun a ea eb => by simpa [T,ea,eb] using hi a⟩, ?_⟩
  rintro r ⟨jr,lr,rr⟩
  apply u
  intro a
  by_cases ea : a = l
  · subst a; simpa [T] using lr
  by_cases eb : a = j
  · subst a; simpa [T,hj.symm] using jr
  simpa [T,ea,eb] using rr a eb ea

omit [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I] in
theorem Proper.original [Nonempty J] (h : R.Proper) : R.Original :=
  fun b => h _ (fun j => Or.inr ⟨b j,rfl⟩)
    ⟨Classical.arbitrary J,b (Classical.arbitrary J),rfl⟩

namespace Coding
variable (C : R.Coding)

/-- A word with its j-th bit unspecified. -/
def fits (j : J) (w : J → Bool) (i : I) : Prop := ∀ a, a ≠ j → C.v i a = w a

/-- A selector takes exactly one label above each deletion of bit j and
does not collide with an old set on any two-deletion fiber. -/
structure Selector (j : J) (A : Finset I) : Prop where
  one : ∀ w, ∃! i, i ∈ A ∧ C.fits j w i
  two : ∀ l, l ≠ j → ∀ c : Y l, ∀ i u,
    i ∈ A → u ∈ A → i ∈ R.B l c → u ∈ R.B l c →
    (∀ a, a ≠ j → a ≠ l → C.v i a = C.v u a) → i = u

theorem old_one (one : R.Once) (j : J) (b : Y j) (w : J → Bool) :
    ∃! i, i ∈ R.B j b ∧ C.fits j w i := by
  obtain ⟨x,hx,_⟩ := C.face w
  obtain ⟨i,hi⟩ := card_eq_one.mp (one j x b)
  have h (u : I) : u ∈ R.B j b ∧ C.fits j w u ↔ u = i := by
    rw [← mem_singleton, ← hi]
    simp [returned, fits, hx]
  exact ⟨i, (h i).mpr rfl, fun u => (h u).mp⟩

theorem old_selector (one : R.Once) (two : R.Twice) (j : J) (b : Y j) :
    C.Selector j (R.B j b) := by
  refine ⟨C.old_one one j b, ?_⟩
  intro l ne c i u hi hu ci cu same
  obtain ⟨x,hx,_⟩ := C.face (C.v u)
  exact (two j l ne b c x).unique
    ⟨hi, ci, fun a aj al => (hx i a).mpr (same a aj al)⟩
    ⟨hu, cu, fun a _ _ => (hx u a).mpr rfl⟩

include C in
omit [DecidableEq J] in
theorem cover (m : R.Matched) (l : J) (i : I) : ∃ c, i ∈ R.B l c := by
  obtain ⟨x,hx,_⟩ := C.face (C.v i)
  have mem := (hx i l).mpr rfl
  have p : 0 < (R.fresh l).E (fun a => bit i (R.S l a)) :=
    Law.positive _ (fun _ => (bit_bounds _ _).1) ⟨x l, by simp [bit,mem]⟩
  rw [m] at p
  by_contra! h
  simp [bit,h,Law.const] at p

end Coding
end Replacement
end CubeTest
