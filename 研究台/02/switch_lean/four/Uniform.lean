/- SPDX-License-Identifier: Apache-2.0
   A common positive-ticket budget of m+4 independent of length. -/
import Four

noncomputable section
namespace FourExtra
open GridProbe WordProbe Module
variable {V S : Type*} [AddCommGroup S] [Module ℚ S] [FiniteDimensional ℚ S]
variable {B : Blending V} {T : List V → ℚ}

theorem short (A : Hidden V S T) (aff : Affine B T) {n : ℕ} {w : List V}
    (hw : w.length=n+1) (quiet : Quiet T (n+1)) (live : T w ≠ 0) :
    ∃ s : Schedule V, Thin s ∧ (expand s).length = n+1 ∧ T (expand s) ≠ 0 ∧
      3 * (s.length-1) ≤ finrank ℚ S + 1 ∧ n ≤ finrank ℚ S := by
  have bound := costs hw live (fun i hi => A.rows_finite (by omega) (by omega))
  have eq : (clipped T n).length = n := by simp [clipped,profile]
  have cmp : (clipped T n).sum ≤ (profile T n).sum := by
    have e := List.sum_le_sum (l:=profile T n) (f:=fun i => min 3 i) (g:=id)
      (fun i _ => min_le_right _ _)
    simpa [clipped] using e
  have upper := cmp.trans (A.profile_bound quiet)
  have co : Affine B (fun _ => (1:ℚ)) := by intro _ _ _ _ _ _;ring
  obtain ⟨a,_,_⟩ := List.exists_cons_of_ne_nil
    (show w ≠ [] by intro e; simp [e] at hw)
  obtain ⟨x,t,s,pos,lim,thin,len,_,nz,price⟩ := thin_performance B n T _ w eq aff bound
    hw live _ a co one_ne_zero
  obtain ⟨z,lz,_,_,hsize⟩ := A.detect aff hw quiet live
  refine ⟨(t,x)::s,?_,by omega,nz,by rw [List.length_cons];omega,by omega⟩
  intro i hi
  rcases List.mem_cons.mp hi with e|e
  · subst i; exact ⟨pos,by simp;omega⟩
  · exact thin i e

def Window4 {m : ℕ} (h : ℕ) (s : Schedule (Vec m)) : Prop :=
  Thin s ∧ 2 ≤ (expand s).length ∧
    3 * (s.length-1) ≤ h+1 ∧ (expand s).length ≤ h+1

/-- The length-only stopping threshold h+1 still holds with just four extra
    tickets per distribution. The switch cap floor((h+1)/3) is unchanged.
    We do NOT claim that length plus switches remains at most h+1. -/
theorem uniform {m : ℕ} {F : List (Vec m) → ℚ}
    (A : Hidden (Vec m) S F) (h : LinearSlots F) (R : ℕ) (room : 4 ≤ R) :
    (∀ s : Schedule (Vec m), Window4 (finrank ℚ S) s →
      legal (fun _ => R) s → F (expand s) = 0) ↔
    (∀ w : List (Vec m), 2 ≤ w.length → F w = 0) := by
  classical
  refine ⟨?_,fun quiet s win _ => quiet _ win.2.1⟩
  intro tested w len
  have zero : ∀ z : List (Mass m), 2 ≤ z.length → restrictToMass F z = 0 := by
    intro z hz
    by_contra bad
    have e : ∃ k, ∃ y : List (Mass m), y.length=k ∧ 2≤k ∧ restrictToMass F y ≠ 0 :=
      ⟨_,z,rfl,hz,bad⟩
    let n := Nat.find e - 1
    obtain ⟨y,ly,py,ny⟩ := Nat.find_spec e
    have ey : y.length=n+1 := by dsimp [n];omega
    have quiet : Quiet (restrictToMass F) (n+1) := by
      intro u hu lu
      by_contra nz
      have := Nat.find_min' e ⟨u,rfl,hu,nz⟩
      dsimp [n] at lu
      omega
    obtain ⟨s,thin,es,ok,cost,limit⟩ := short (restrictHidden A) (affine h) ey quiet ny
    let s' : Schedule (Vec m) := s.map fun a => (a.1,a.2.val)
    have shape' : shape s' = shape s := by simp [s',shape,Function.comp_def]
    have nz : F ([] ++ expand s') ≠ 0 := by
      simpa [restrictToMass,expand_map,s'] using ok
    have mass (a) (ha : a ∈ s') : UnitMass a.2 := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact x.2.property
    have pay (a) (ha : a ∈ s') : a.1 ≤ R := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact (thin x hx).2.trans room
    obtain ⟨v,eq,leg,ev⟩ := replace_blocks h (fun _ => R) [] s' mass pay nz
    apply ev
    simp only [List.nil_append]
    apply tested v _ leg
    have e' := eq.trans shape'
    have lv : v.length = s.length := by simpa [shape] using congrArg List.length e'
    have lens : (expand v).length=n+1 := by rw [length_expand,e',← length_expand,es]
    refine ⟨?_,by omega,by omega,by omega⟩
    intro a ha
    have mem : a.1 ∈ shape v := List.mem_map_of_mem ha
    rw [e'] at mem
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp mem
    exact eb ▸ thin b hb
  by_contra live
  obtain ⟨u,lu,ok⟩ := h.pure w live
  have z := zero (u.map pick) (by simp; omega)
  apply ok
  simpa only [restrictToMass,List.map_map,Function.comp_def,pick] using z

end FourExtra
