/-
SPDX-License-Identifier: Apache-2.0
Exact maximum among all finite replacement laws with a fixed label law.
-/
import Incidence

open Finset Function
noncomputable section
namespace CubeTest

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def risks (J : Type) [Fintype J] [DecidableEq J] (p : I → ℝ) : Set ℝ :=
  {q | ∃ (X Y : J → Type) (_ : ∀ j, Fintype (X j)) (_ : ∀ j, Fintype (Y j))
    (R : Raw I X Y), R.Matched ∧ R.Proper ∧ q = R.failure ∧ ∀ i, p i = R.marginal i}

/-- The maximum is achieved by the cyclic construction. The label i is
an actual minimizer of p, not an auxiliary lower bound. -/
theorem optimal_failure [Nonempty J] (p : I → ℝ)
    (n : Fintype.card I = 2 ^ Fintype.card J) (h : Obstruction J p) :
    ∃ i, (∀ u, p i ≤ p u) ∧
      IsGreatest (risks J p) (2 ^ Fintype.card J * p i) := by
  obtain ⟨f,W,pm⟩ := (threshold_iff p n).mp h
  let r := fun j => Cyclic.largest (W j)
  let R := Cyclic.model f W r
  have e (i : I) : p i = R.marginal i := (pm i).trans (Cyclic.marginal f W r i).symm
  obtain ⟨i,hi,he⟩ := Cyclic.largest_failure f W
  refine ⟨i,fun u => by rw [e,e]; exact hi u,?_,?_⟩
  · exact ⟨_,_,inferInstance,inferInstance,R,Cyclic.matched f W r,Cyclic.proper f W r,
      by rw [e]; exact he.symm,e⟩
  · rintro q ⟨X,Y,fX,fY,Q,m,t,rq,eq⟩
    rw [rq,eq]
    exact Q.cap m t n i

end CubeTest
