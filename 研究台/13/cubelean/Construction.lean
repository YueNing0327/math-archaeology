/-
SPDX-License-Identifier: Apache-2.0
Each axis has a bit law W. Shift mass θ from each direct alternative to
the corresponding XOR alternative. Zero direct weights are allowed.
-/
import Cyclic

open Finset Function
noncomputable section
namespace CubeTest

namespace Cyclic

structure Rate (W : Law Bool) where
  θ : ℝ
  pos : 0 < θ
  cap : ∀ b, θ ≤ W.w b

def largest (W : Law Bool) : Rate W where
  θ := min (W.w true) (W.w false)
  pos := lt_min (W.pos true) (W.pos false)
  cap b := by cases b; exact min_le_right _ _; exact min_le_left _ _

abbrev Draw := Bool × Bool

def changed (W : Law Bool) (r : Rate W) : Weights Draw where
  w a := if a.1 then r.θ else W.w a.2 - r.θ
  nonneg a := by split; exact r.pos.le; exact sub_nonneg.mpr (r.cap _)
  total := by
    have h := W.total
    rw [Fintype.sum_bool] at h
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    linarith

def original (W : Law Bool) : Weights Bool := ⟨W.w,fun b => (W.pos b).le,W.total⟩

theorem read_mass (W : Law Bool) (r : Rate W) (g : Bool → Bool) :
    (∑ a : Draw, (changed W r).w a * if g a.1 = a.2 then 1 else 0) = W.w (g false) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [changed]

theorem direct_mass (W : Law Bool) (b : Bool) :
    (∑ a, (original W).w a * if b = a then 1 else 0) = W.w b := by
  simp [original]

theorem changed_mass (W : Law Bool) (r : Rate W) :
    (∑ a : Draw, (changed W r).w a * if a.1 then 1 else 0) = 2 * r.θ := by
  rw [Fintype.sum_prod_type]
  simp [changed,two_mul]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (f : I ≃ (J → Bool)) (W : J → Law Bool) (r : ∀ j, Rate (W j))

def model : Raw I (fun _ : J => Draw) (fun _ => Bool) where
  old j := original (W j)
  fresh j := changed (W j) (r j)
  B j b := univ.filter fun i => f i j = b
  S j a := univ.filter fun i => read j a.1 (f i) = a.2

omit [DecidableEq J] in
theorem old_rate (i : I) (j : J) :
    (∑ b, ((model f W r).old j).w b * bit i ((model f W r).B j b)) = (W j).w (f i j) := by
  simp only [model,bit,mem_filter,mem_univ,true_and]
  exact direct_mass _ _

omit [DecidableEq J] in
theorem marginal (i : I) :
    (model f W r).marginal i = ∏ j, (W j).w (f i j) :=
  prod_congr rfl fun j _ => old_rate f W r i j

omit [DecidableEq J] in
theorem matched : (model f W r).Matched := by
  intro i j
  rw [old_rate]
  simp only [model,bit,mem_filter,mem_univ,true_and]
  exact read_mass (W j) (r j) fun d => read j d (f i)

omit [DecidableEq J] [DecidableEq I] in
theorem unique_label (x : J → Draw) (a : J) (first : (x a).1 = false) :
    ∃! i, ∀ j, i ∈ (model f W r).S j (x j) := by
  let d := fun j => (x j).1
  let w := fun j => (x j).2
  have bij := (mixed_bijective d a first).comp f.bijective
  have charac (i : I) : (∀ j, i ∈ (model f W r).S j (x j)) ↔ (mixed d ∘ f) i = w := by
    simp only [model, mem_filter, mem_univ, true_and]
    exact funext_iff.symm
  obtain ⟨i,hi,u⟩ := bij.existsUnique w
  exact ⟨i,(charac i).mpr hi, fun z hz => u z ((charac z).mp hz)⟩

omit [DecidableEq I] in
theorem proper : (model f W r).Proper := by
  let M := model f W r
  intro T h ex
  obtain ⟨a,b,_,e⟩ := ex
  have rep (j : J) : ∃ x : Draw, M.S j x = T j := by
    rcases h j with ⟨x,_,hx⟩ | ⟨u,_,hu⟩
    · exact ⟨x,hx⟩
    · exact ⟨(false,u),hu⟩
  choose x hx using rep
  let y := update x a (false,b)
  have rep' (j : J) : M.S j (y j) = T j := by
    by_cases eq : j = a
    · subst j; rw [show y a = (false,b) from update_self _ _ _]; exact e
    · rw [show y j = x j from update_of_ne eq _ _]; exact hx j
  have u := unique_label f W r y a (by simp [y])
  change ∃! i, ∀ j, i ∈ M.S j (y j) at u
  simp only [rep'] at u
  exact u

end Cyclic
end CubeTest
