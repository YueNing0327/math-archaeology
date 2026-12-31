/- SPDX-License-Identifier: Apache-2.0
   Stop on a finite set of strictly positive tickets. -/
import Blocks

noncomputable section
namespace GridProbe
open WordProbe Module
variable {m : ℕ} {T : List (Vec m) → ℚ}

lemma LinearSlots.left (h : LinearSlots T) (w : List (Vec m)) :
    LinearSlots (fun v => T (w++v)) := by
  intro u v x
  simpa only [List.append_assoc] using h (w++u) v x

lemma LinearSlots.pure (h : LinearSlots T) (w : List (Vec m)) (live : T w ≠ 0) :
    ∃ u : List (Fin m), u.length = w.length ∧ T (u.map atom) ≠ 0 := by
  induction w generalizing T with
  | nil => exact ⟨[],rfl,live⟩
  | cons x w ih =>
    have e : ∃ i : Fin m, T (atom i::w) ≠ 0 := by
      by_contra bad
      apply live
      have sum := h [] w x
      rw [show T (x::w) = _ from sum]
      apply Finset.sum_eq_zero
      intro i _
      have z : T (atom i::w) = 0 := by by_contra nz;exact bad ⟨i,nz⟩
      simp [z]
    obtain ⟨i,ok⟩ := e
    obtain ⟨u,len,nz⟩ := ih (h.left [atom i]) ok
    exact ⟨i::u,by simp [len],nz⟩

/-- All signed vectors of mass one are allowed internally in the proof.
    The final probes themselves have strictly positive integer counts. -/
abbrev Mass (m : ℕ) := { x : Vec m // UnitMass x }

def pick (i : Fin m) : Mass m := ⟨atom i,by simp [UnitMass,atom,Pi.single_apply]⟩

def blend (m : ℕ) : Blending (Mass m) where
  mix s x y := ⟨fun i => (1-s)*x.val i + s*y.val i, by
    unfold UnitMass
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.property,y.property]
    ring⟩
  zero x y := by ext;simp
  one x y := by ext;simp

def restrictToMass (T : List (Vec m) → ℚ) (w : List (Mass m)) : ℚ := T (w.map Subtype.val)

lemma affine (h : LinearSlots T) : Affine (blend m) (restrictToMass T) := by
  intro u v x y s _
  simp only [restrictToMass,List.map_append,List.map_cons]
  rw [h _ _ (blend m |>.mix s x y).val,h _ _ x.val,h _ _ y.val,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [blend]
  ring

variable {S : Type*} [AddCommGroup S] [Module ℚ S]

def restrictHidden (A : Hidden (Vec m) S T) : Hidden (Mass m) S (restrictToMass T) where
  load w := A.load (w.map Subtype.val)
  read w := A.read (w.map Subtype.val)
  split u v hu hv := by
    simp only [restrictToMass,List.map_append]
    exact A.split _ _ (by simpa using hu) (by simpa using hv)

variable [FiniteDimensional ℚ S]

def Window (h : ℕ) (s : Schedule (Vec m)) : Prop :=
  RealRuns s ∧ 2 ≤ (expand s).length ∧
    3 * (s.length-1) ≤ h+1 ∧ s.length-1 + (expand s).length ≤ h+1

lemma block_room {V : Type*} (s : Schedule V) (a : ℕ × V)
    (ha : a ∈ s) : a.1 ≤ (expand s).length := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    cases b
    simp only [expand,List.length_append,List.length_replicate]
    rcases List.mem_cons.mp ha with e|e
    · subst a; simp
    · exact (ih e).trans (Nat.le_add_left _ _)

/-- Each run of t occupies exactly t positions and is tested using denominator m+R(t).
    It suffices to take R(t)=t, or to take R(t)=h+1 for a common ticket budget. -/
theorem all_tickets (A : Hidden (Vec m) S T) (h : LinearSlots T)
    (R : ℕ → ℕ) (room : ∀ t, t ≤ finrank ℚ S + 1 → t ≤ R t) :
    (∀ s : Schedule (Vec m), Window (finrank ℚ S) s → legal R s → T (expand s) = 0) ↔
    (∀ w : List (Vec m), 2 ≤ w.length → T w = 0) := by
  refine ⟨?_,fun quiet s win _ => quiet _ win.2.1⟩
  intro tested w len
  have zero : ∀ z : List (Mass m), 2 ≤ z.length → restrictToMass T z = 0 := by
    apply ((restrictHidden A).all_words (affine h)).mp
    intro z hz cut short
    obtain ⟨s,hs,sw,real⟩ := decompose z (by omega)
    let s' : Schedule (Vec m) := s.map fun a => (a.1,a.2.val)
    have shape' : shape s' = shape s := by simp [s',shape,Function.comp_def]
    have ez : z.map Subtype.val = expand s' := by
      rw [← hs]
      exact expand_map _ _
    have mz : (expand s').length=z.length := by rw [← ez]; simp
    by_contra live
    have ne : T ([] ++ expand s') ≠ 0 := by simpa [restrictToMass,ez] using live
    have mass (a) (ha : a ∈ s') : UnitMass a.2 := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact x.2.property
    obtain ⟨v,eq,ok,nz⟩ := replace_blocks h R [] s' mass
      (fun a ha => room _ ((block_room s' a ha).trans (by omega))) ne
    apply nz
    simp only [List.nil_append]
    apply tested v _ ok
    have lv : v.length = s.length := by simpa [shape] using congrArg List.length (eq.trans shape')
    have ev : (expand v).length = z.length := by rw [← mz,length_expand,length_expand,eq]
    exact ⟨shape_transfer (eq.trans shape') real,by omega,by omega,by omega⟩
  by_contra live
  obtain ⟨u,lu,ok⟩ := h.pure w live
  have z := zero (u.map pick) (by simp; omega)
  apply ok
  simpa only [restrictToMass,List.map_map,Function.comp_def,pick] using z

end GridProbe
