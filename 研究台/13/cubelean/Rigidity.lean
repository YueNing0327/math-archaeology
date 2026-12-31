/-
SPDX-License-Identifier: Apache-2.0
Agreement of selectors propagates across adjacent fibers and hence across
all fibers. A third point in a two-element fiber is impossible.
-/
import Selectors

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement.Coding
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  {R : Replacement I X Y} {C : R.Coding} {j : J} {A D : Finset I}

def agree (C : R.Coding) (j : J) (A D : Finset I) (w : J → Bool) : Prop :=
  ∃ i, i ∈ A ∧ i ∈ D ∧ C.fits j w i

theorem propagate (m : R.Matched) (one : R.Once)
    (s : C.Selector j A) (t : C.Selector j D) (l : J) {v w : J → Bool}
    (step : ∀ a, a ≠ l → v a = w a) (atV : C.agree j A D v) :
    C.agree j A D w := by
  obtain ⟨i,ia,id,iv⟩ := atV
  by_cases ne : l = j
  · subst l
    exact ⟨i,ia,id,fun a aj => (iv a aj).trans (step a aj)⟩
  obtain ⟨u,⟨ua,uw⟩,_⟩ := s.one w
  obtain ⟨z,⟨zd,zw⟩,_⟩ := t.one w
  by_cases ui : u = i
  · subst u; exact ⟨i,ia,id,uw⟩
  by_cases zi : z = i
  · subst z; exact ⟨i,ia,id,zw⟩
  obtain ⟨c,ci⟩ := C.cover m l i
  have cu : u ∉ R.B l c := fun h => ui (s.two l ne c u i ua ia h ci (fun a aj al =>
    (uw a aj).trans ((step a al).symm.trans (iv a aj).symm)))
  have cz : z ∉ R.B l c := fun h => zi (t.two l ne c z i zd id h ci (fun a aj al =>
    (zw a aj).trans ((step a al).symm.trans (iv a aj).symm)))
  have uz : C.v z = C.v u := C.complete j fun a aj => (zw a aj).trans (uw a aj).symm
  obtain ⟨r,⟨cr,hr⟩,_⟩ := C.old_one one l c (C.v u)
  have ur : C.v u = C.v r := (C.complete l hr).symm
  have h : u = z := C.pair ur (uz.trans ur) (fun e => cu (e ▸ cr)) (fun e => cz (e ▸ cr))
  exact ⟨u,ua,h.symm ▸ zd,uw⟩

theorem global_agreement (m : R.Matched) (one : R.Once)
    (s : C.Selector j A) (t : C.Selector j D) {i : I} (ia : i ∈ A) (id : i ∈ D)
    (w : J → Bool) : C.agree j A D w := by
  let path := fun (T : Finset J) (a : J) => if a ∈ T then w a else C.v i a
  have reach (T : Finset J) : C.agree j A D (path T) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨i,ia,id,fun a _ => by simp [path]⟩
    | @insert l T _ ih =>
      exact propagate m one s t l (fun a ne => by simp [path,ne]) ih
  simpa [path] using reach univ

theorem dichotomy (m : R.Matched) (one : R.Once)
    (s : C.Selector j A) (t : C.Selector j D) :
    D = A ∨ D = Aᶜ := by
  by_cases common : ∃ i, i ∈ A ∧ i ∈ D
  · obtain ⟨r,ra,rd⟩ := common
    left
    ext i
    obtain ⟨u,ua,ud,uw⟩ := global_agreement m one s t ra rd (C.v i)
    constructor
    · intro hi
      have e : i = u := (t.one (C.v i)).unique ⟨hi,fun _ _ => rfl⟩ ⟨ud,uw⟩
      exact e.symm ▸ ua
    · intro hi
      have e : i = u := (s.one (C.v i)).unique ⟨hi,fun _ _ => rfl⟩ ⟨ua,uw⟩
      exact e.symm ▸ ud
  · right
    ext i
    rw [mem_compl]
    refine ⟨fun h k => common ⟨i,k,h⟩, ?_⟩
    intro ni
    by_contra nd
    obtain ⟨u,⟨ua,uw⟩,_⟩ := s.one (C.v i)
    obtain ⟨z,⟨zd,zw⟩,_⟩ := t.one (C.v i)
    have e : u = z := C.pair (C.complete j uw) (C.complete j zw)
      (fun e => ni (e ▸ ua)) (fun e => nd (e ▸ zd))
    exact common ⟨z,e ▸ ua,zd⟩

omit [DecidableEq J] in
theorem mate (C : R.Coding) (i : I) : ∃ z, z ≠ i ∧ C.v z = C.v i := by
  by_contra! h
  have e : (C.group (C.v i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have l (u : I) (hu : u ∈ C.group (C.v i)) : u = i := by
      by_contra ne
      exact h u ne (mem_filter.mp hu).2
    exact (l a ha).trans (l b hb).symm
  have q := C.group_size (C.v i)
  rw [C.even] at q
  omega

theorem complementary (C : R.Coding) (m : R.Matched) (one : R.Once) (two : R.Twice)
    (j : J) (b : Y j) : ∃ c, R.B j c = (R.B j b)ᶜ := by
  obtain ⟨i,⟨hi,_⟩,_⟩ := C.old_one one j b (fun _ => false)
  obtain ⟨z,ne,v⟩ := C.mate i
  obtain ⟨c,hc⟩ := C.cover m j z
  rcases dichotomy m one (C.old_selector one two j b) (C.old_selector one two j c) with e|e
  · rw [e] at hc
    exact (ne ((C.old_one one j b (C.v i)).unique
      ⟨hc,fun a _ => congrFun v a⟩ ⟨hi,fun _ _ => rfl⟩)).elim
  · exact ⟨c,e⟩

end Replacement.Coding
end CubeTest
