/-
SPDX-License-Identifier: Apache-2.0
Realization of an arbitrary proper-face switch, not just cyclic XOR.
-/
import Switch

open Finset Function
noncomputable section
namespace CubeTest

namespace Gate
open Cyclic Replacement
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {f : I ≃ (J → Bool)} {v : I → J → Bool} (g : Gate f v)
  (W : J → Law Bool) (r : ∀ j, Rate (W j))

def cuts (f : I ≃ (J → Bool)) (v : I → J → Bool) (j : J) (a : Draw) : Finset I :=
  block (if a.1 then v else (f : I → J → Bool)) j a.2

def system (_g : Gate f v) (W : J → Law Bool) (r : ∀ j, Rate (W j)) :
    Raw I (fun _ : J => Draw) (fun _ => Bool) where
  old j := original (W j)
  fresh j := changed (W j) (r j)
  B j b := block f j b
  S := cuts f v

omit [DecidableEq J] [Fintype J] [DecidableEq I] in
theorem cuts_eq (x : J → Draw) (j : J) :
    cuts f v j (x j) = block (splice f v (fun l => (x l).1)) j (x j).2 := by
  ext i
  simp only [cuts, in_block, splice]
  split <;> rfl

omit [DecidableEq J] in
theorem marginal (i : I) :
    (g.system W r).marginal i = ∏ j, (W j).w (f i j) := by
  unfold Raw.marginal
  refine prod_congr rfl fun j _ => ?_
  simp only [system,bit,in_block]
  exact direct_mass _ _

omit [DecidableEq J] in
theorem matched : (g.system W r).Matched := by
  intro i j
  let test := fun b : Bool => if b then v i j else f i j
  have e (a : Draw) : bit i (cuts f v j a) = if test a.1 = a.2 then 1 else 0 := by
    simp only [cuts,bit,in_block,test]; split <;> rfl
  simp only [system,e]
  rw [read_mass]
  simp [test,bit,in_block,original]

omit [DecidableEq I] in
theorem compatible : (g.system W r).Proper := by
  intro T h ex
  obtain ⟨a,b,_,e⟩ := ex
  have rep (j : J) : ∃ x, cuts f v j x = T j := by
    rcases h j with ⟨x,_,hx⟩ | ⟨u,_,hu⟩
    · exact ⟨x,hx⟩
    · exact ⟨(false,u),hu⟩
  choose x hx using rep
  let y := update x a (false,b)
  have hy (j : J) : cuts f v j (y j) = T j := by
    by_cases eq : j = a
    · subst j; rw [show y a = (false,b) from update_self _ _ _]; exact e
    · rw [show y j = x j from update_of_ne eq _ _]; exact hx j
  let d := fun j => (y j).1
  have u := (g.proper d ⟨a,by simp [d,y]⟩).existsUnique (fun j => (y j).2)
  have ht (i : I) : (∀ j, i ∈ T j) ↔ splice f v d i = fun j => (y j).2 := by
    rw [funext_iff]
    exact forall_congr' fun j => by rw [← hy j, cuts_eq, in_block]
  obtain ⟨i,hi,hu⟩ := u
  exact ⟨i,(ht i).mpr hi,fun z hz => hu z ((ht z).mp hz)⟩

theorem exact_failure : (g.system W r).failure = ∏ j, (2 * (r j).θ) := by
  let a := fun j (x : Draw) => (changed (W j) (r j)).w x * if x.1 then 1 else 0
  calc
    _ = ∑ x : J → Draw, ∏ j, a j (x j) := by
      unfold Raw.failure
      refine sum_congr rfl fun x _ => ?_
      have h := g.failure_iff (fun j => (x j).1) (fun j => (x j).2)
      simp only [system,cuts_eq,a,prod_mul_distrib,prod_boole,mem_univ,forall_const,h]
      rfl
    _ = ∏ j, ∑ b, a j b := (Fintype.prod_sum a).symm
    _ = _ := prod_congr rfl fun j _ => changed_mass (W j) (r j)

theorem realized :
    (g.system W r).Matched ∧ (g.system W r).Proper ∧
    (∀ i, (g.system W r).marginal i = ∏ j, (W j).w (f i j)) ∧
    (g.system W r).failure = (∏ j, 2 * (r j).θ) ∧ 0 < (g.system W r).failure := by
  refine ⟨g.matched W r,g.compatible W r,g.marginal W r,g.exact_failure W r,?_⟩
  rw [g.exact_failure]
  exact prod_pos fun j _ => mul_pos (by norm_num) (r j).pos

end Gate
end CubeTest
