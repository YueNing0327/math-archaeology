/-
SPDX-License-Identifier: Apache-2.0
The direct concatenation Q versus the maximum. On positive-prior rows,
additivity is literally a sum of axis functions on the support rectangle.
-/
import Criterion

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

theorem same_rho (h : B.u = B.nu) : B.rho = B.nu := by
  by_cases e : B.eps = 1
  · exact (B.full e).2.1
  ext c
  rw [rho,ite_eq_right e,h,← one_sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm e))]

theorem direct_if_equal (h : B.u = B.nu) : conditional B.Q = B.M := by
  have r := B.same_rho h
  have a : B.FlatOnChange := fun _ _ _ d => (d (congrFun r _)).elim
  have b : B.AdditiveResidual := by
    intro i _
    exact ⟨0,fun _ _ => 0,fun _ _ => by simp [r]⟩
  have g := B.equality_of_tests a b
  have u := B.reference
  simp [r,h,divg] at g u
  exact sub_left_inj.mp (u.trans g.symm)

theorem direct_pos (p : 0 < B.eps) : conditional B.Q = B.M ↔ B.u = B.nu := by
  refine ⟨?_,B.direct_if_equal⟩
  intro m
  by_contra d
  have h := (B.original_strict p d).trans_le B.peeling.2
  rw [← B.reference,m] at h
  exact lt_irrefl _ h

theorem direct_zero (z : B.eps = 0) :
    conditional B.Q = B.M ↔ B.AdditiveResidual := by
  have r : B.rho = B.u := by ext; simp [rho,z]
  have e : B.FlatOnChange := by
    intro i p
    have t := single_le_sum (s := univ) (f := B.peeled)
      (fun a _ => B.peeled_nonneg a) (mem_univ i)
    exact ((p.trans_le t).ne z.symm).elim
  have t := B.criterion
  rw [z,sub_zero,one_mul,r,← B.reference,and_iff_right e,sub_left_inj,eq_comm] at t
  exact t

def RectTest : Prop :=
  ∀ i, B.peeled i = 0 → ∃ g : ∀ j, X j → ℝ, ∀ c : Cells X,
    (∀ j, 0 < B.P i j (c j)) →
      Real.log (B.rho c / B.nu c) = ∑ j, g j (c j)

theorem rect_iff [Nonempty J] (p : ∀ i, 0 < B.p i) :
    B.AdditiveResidual ↔ B.RectTest := by
  let k := Classical.arbitrary J
  constructor
  · intro h i t
    obtain ⟨a,g,e⟩ := h i t
    refine ⟨fun j x => (if j = k then a else 0) + g j x,fun c HC => ?_⟩
    have q : B.Q i c ≠ 0 := (mul_pos (p i) (prod_pos fun j _ => HC j)).ne'
    rw [Real.log_div (B.residual_support i t c q).ne' (B.nu_pos c).ne',sum_add_distrib]
    simpa only [sum_ite_eq',mem_univ,ite_true] using e c q
  · intro h i t
    obtain ⟨g,e⟩ := h i t
    refine ⟨0,g,fun c q => ?_⟩
    have HC (j : J) : 0 < B.P i j (c j) :=
      lt_of_le_of_ne (B.hP _ _ _) ((B.feasible.support q).2 j).symm
    have z := e c HC
    rw [Real.log_div (B.residual_support i t c q).ne' (B.nu_pos c).ne'] at z
    exact z.trans (zero_add _).symm

theorem equality_rectangle [Nonempty J] (p : ∀ i, 0 < B.p i) :
    B.M - B.eta = (1-B.eps)*divg B.rho B.nu ↔ B.FlatOnChange ∧ B.RectTest := by
  rw [B.criterion,B.rect_iff p]

end Model
end Peel
