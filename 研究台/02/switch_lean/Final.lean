/- SPDX-License-Identifier: Apache-2.0
    Dimension and switch budget are sharp at every endpoint. -/
import Realize

noncomputable section
namespace WordProbe
open Module

variable {V : Type*} {T : List V → ℚ}

def canonical (T : List V → ℚ) : Hidden V (hull T) T where
  load u := if h : u ≠ [] then state T u h else 0
  read v :=
    { toFun := fun s => s.val v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  split u v hu hv := by
    have e := List.length_pos_iff.mp hu
    have f := List.length_pos_iff.mp hv
    simp [e,f,state,residual]

namespace Sharp

lemma flats (h : ℕ) : ∃ T : Response, Fits T (List.replicate h 1) ∧ Need T (h+1) 0 := by
  induction h with
  | zero =>
    refine ⟨pad seed,?_,seeding.padding⟩
    intro i
    exact Fin.elim0 i
  | succ h ih =>
    obtain ⟨T,H,N⟩ := ih
    exact ⟨pad T,by rw [List.replicate_succ];exact fits_pad H,N.padding⟩

/-- Including the no-switch case. -/
lemma bounded (d h : ℕ) (budget : 3*d ≤ h+1) :
    ∃ T : Response, FiniteDimensional ℚ (hull T) ∧ finrank ℚ (hull T) ≤ h ∧
      Affine bernoulli T ∧ Only T (h+1-d) ∧ (∃ w, T w ≠ 0) ∧
      ∀ w, T w ≠ 0 → d ≤ switches w := by
  by_cases pos : 0 < d
  · obtain ⟨b,T,cost,⟨A⟩,aff,supp,least⟩ := staircase d h pos budget
    obtain ⟨w,nz,_⟩ := least.1
    exact ⟨T,A.hull_cost.1,A.hull_cost.2.trans cost.le,aff,supp,⟨w,nz⟩,
      fun v hv => least.2 ⟨v,hv,rfl⟩⟩
  · have e : d = 0 := by omega
    subst d
    obtain ⟨T,H,N⟩ := flats h
    let A := build (b:=List.replicate h 1) (T:=T) (by simpa using N.supp) H
    have cost := A.hull_cost
    rw [block_cost] at cost
    exact ⟨T,cost.1,by simpa using cost.2,N.aff,N.supp,N.live,N.necessary⟩

/-- The staircase is sharp for genuine finite-dimensional linear dynamics.
    Apply 'realize' and 'realize_affinely' to run this response as one fixed
    initial map, transition family and final map on 'hull T'. -/
theorem exact_model (d h : ℕ) (budget : 3*d ≤ h+1) :
    ∃ T : Response, FiniteDimensional ℚ (hull T) ∧ finrank ℚ (hull T) = h ∧
      Affine bernoulli T ∧ Only T (h+1-d) ∧
      IsLeast {s : ℕ | ∃ w : List Letter, T w ≠ 0 ∧ switches w = s} d := by
  obtain ⟨T,finite,limit,aff,level,⟨w,nz⟩,necessary⟩ := bounded d h budget
  have len := level _ nz
  have ln : w.length = (h-d)+1 := by omega
  have quiet : Quiet T (h-d+1) := by
    intro u _ hu
    by_contra live
    have := level _ live
    omega
  obtain ⟨z,lz,live,_,bound⟩ := (canonical T).detect aff ln quiet nz
  have lower := necessary z live
  refine ⟨T,finite,by omega,aff,level,?_,?_⟩
  · exact ⟨z,live,by omega⟩
  · rintro _ ⟨u,a,rfl⟩
    exact necessary _ a

end Sharp
end WordProbe
