/-
SPDX-License-Identifier: Apache-2.0
Remove the zero-prior rows from the sharp example, or from any input.
The two transportation polytopes have exactly the same entropy values.
-/
import SharpEntropy

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

abbrev Live := {i // 0 < B.p i}

omit [Fintype J] [DecidableEq J] in
theorem sum_live (f : I → ℝ) (z : ∀ i, B.p i = 0 → f i = 0) :
    (∑ i : B.Live, f i.val) = ∑ i, f i := by
  rw [← sum_subtype (univ.filter fun i => 0 < B.p i) (p := fun i => 0 < B.p i) (by simp) f]
  refine sum_subset (filter_subset _ _) fun i _ hi => z i ?_
  exact le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (B.hp i)

def trim : Model B.Live X where
  p i := B.p i.val
  hp i := i.property.le
  total := (B.sum_live B.p (fun _ e => e)).trans B.total
  P i := B.P i.val
  hP i := B.hP i.val
  norm i := B.norm i.val
  live j a := by
    rw [B.sum_live (fun i => B.p i * B.P i j a) (fun i e => by simp [e])]
    exact B.live _ _

omit [Fintype J] [DecidableEq J] in
theorem trim_axis : B.trim.axis = B.axis := by
  ext j a
  exact B.sum_live (fun i => B.p i * B.P i j a) (fun _ e => by rw [e, zero_mul])

omit [DecidableEq J] in
theorem trim_nu : B.trim.nu = B.nu := by ext; rw [nu,B.trim_axis,nu]

def cut (R : Table I X) : Table B.Live X := fun i => R i.val

def extend (R : Table B.Live X) : Table I X := fun i c =>
  if h : 0 < B.p i then R ⟨i,h⟩ c else 0

variable {B}
theorem Fits.trim {R : Table I X} (h : B.Fits R) : B.trim.Fits (B.cut R) :=
  ⟨fun i => h.nn i.val,fun i => h.row i.val,fun i => h.test i.val⟩

theorem extend_fits {R : Table B.Live X} (h : B.trim.Fits R) : B.Fits (B.extend R) := by
  have q (i : I) (t : ¬0 < B.p i) : B.p i = 0 := (not_lt.mp t).antisymm (B.hp i)
  constructor
  · intro i c
    by_cases t : 0 < B.p i
    · simpa only [extend,dite_eq_left t] using h.nn ⟨i,t⟩ c
    · simp [extend,t]
  · intro i
    by_cases t : 0 < B.p i
    · simp only [extend,dite_eq_left t]; exact h.row ⟨i,t⟩
    · simp [extend,q i t]
  · intro i j g
    by_cases t : 0 < B.p i
    · simp only [extend,dite_eq_left t]; exact h.test ⟨i,t⟩ j g
    · simp [extend,q i t]

variable (B)
theorem trim_columns {R : Table I X} (h : B.Fits R) :
    column (B.cut R) = column R := by
  ext c
  exact B.sum_live (fun i => R i c) fun i e => by
    by_contra t
    exact (h.support t).1 e

theorem trim_cost {R : Table I X} (h : B.Fits R) :
    conditional (B.cut R) = conditional R := by
  rw [conditional,B.trim_columns h,conditional]
  congr 1
  refine B.sum_live (fun i => ent (R i)) fun i e => ?_
  have g (c : Cells X) : R i c = 0 := by
    by_contra t
    exact (h.support t).1 e
  simp [ent,g]

theorem trim_M : B.trim.M = B.M := by
  apply le_antisymm
  · apply B.trim.M_le
    intro R h
    have e := extend_fits h
    have t := B.trim_cost e
    have z : B.cut (B.extend R) = R := by
      ext i c
      simp only [cut,extend,dite_eq_left i.property]
    rw [z] at t
    exact t.le.trans (B.le_M e)
  · apply B.M_le
    intro R h
    rw [← B.trim_cost h]
    exact B.trim.le_M h.trim

omit [DecidableEq J] in
theorem trim_Q : B.trim.Q = B.cut B.Q := by ext; rfl

theorem trim_u : B.trim.u = B.u := by rw [u,B.trim_Q,B.trim_columns B.feasible,u]

theorem trim_eta : B.trim.eta = B.eta := by
  have e := B.trim.reference
  rw [B.trim_u,B.trim_nu,← B.reference] at e
  rw [B.trim_Q,B.trim_cost B.feasible] at e
  linarith only [e]

theorem trim_eps : B.trim.eps = B.eps := by
  have h (i : B.Live) : B.trim.peeled i = B.peeled i.val := by
    have m := B.trim.greatest_peel i
    rw [B.trim_nu] at m
    exact m.unique (B.greatest_peel i.val)
  rw [eps]
  simp only [h]
  exact B.sum_live B.peeled fun i e => ((B.peeled_le i).trans e.le).antisymm (B.peeled_nonneg i)

theorem trim_rho : B.trim.rho = B.rho := by
  ext
  rw [rho,B.trim_nu,B.trim_eps,B.trim_u,rho]

/-- Sharpness with every retained label strictly positive, for every starting
instance. No comparison of label identities is made across different models. -/
theorem sharp_positive :
    ∃ (A : Type) (_ : Fintype A) (T : Model A X),
      (∀ i, 0 < T.p i) ∧ T.axis = B.axis ∧ T.u = B.u ∧ T.eps = B.eps ∧
      T.M = h2 B.eps ∧ T.M - T.eta = (1-B.eps)*divg B.rho B.nu := by
  classical
  refine ⟨B.blank.Live,inferInstance,B.blank.trim,fun i => i.property,?_,?_,?_,?_,?_⟩
  · rw [B.blank.trim_axis,B.blank_axis]
  · rw [B.blank.trim_u,B.blank_u]
  · rw [B.blank.trim_eps,B.blank_eps]
  · rw [B.blank.trim_M,B.blank_binary]
  · rw [B.blank.trim_M,B.blank.trim_eta]
    exact B.sharp.2.2.2

end Model
end Peel
