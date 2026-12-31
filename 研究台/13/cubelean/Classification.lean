/-
SPDX-License-Identifier: Apache-2.0
Collect the threshold structure in a single theorem. The probability of
failure is an exact product for every obstruction, even with repeated atoms.
-/
import AnyGate
import OptimalFailure

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  {R : Replacement I X Y}
  [Nontrivial J]

namespace Coding
variable (C : R.Coding) (D : R.Reading)

def special (j : J) (a : X j) : ℝ :=
  (if R.S j a = block C.v j true then 1 else 0) +
  (if R.S j a = block C.v j false then 1 else 0)

include D in
theorem special_ne (o : R.Once) (j : J) :
    block C.v j true ≠ block C.v j false := by
  intro e
  obtain ⟨i,_,h⟩ := C.all_cells D o j false true
  have q : i ∈ block C.v j true := (in_block _ _ _ _).mpr h
  rw [e,in_block,h] at q
  contradiction

theorem special_cut (t : R.Tight) (two : R.Twice) (j : J) (a : X j) :
    ∃ u : Cyclic.Draw, R.S j a = Gate.cuts D.code C.v j u ∧
      C.special j a = if u.1 then 1 else 0 := by
  rcases C.four_types t two D j a with ⟨b,e⟩|⟨b,e⟩
  · refine ⟨(false,b),e,?_⟩
    simp [special,e,C.distinct D t.once]
  · refine ⟨(true,b),e,?_⟩
    cases b <;> simp [special,e,C.special_ne D t.once,(C.special_ne D t.once j).symm]

include D in
theorem all_special (t : R.Tight) (full : R.Proper) (x : Point X) :
    (if (R.common x).card ≠ 1 then (1 : ℝ) else 0) = ∏ j, C.special j (x j) := by
  choose u hu eu using fun j => C.special_cut D t full.twice j (x j)
  have h := (C.gate D full).failure_iff (fun j => (u j).1) (fun j => (u j).2)
  simp only [common, hu, Gate.cuts_eq, eu, prod_boole,mem_univ,forall_const,h]

theorem exact_product (t : R.Tight) (full : R.Proper)
    (r : ∀ j, Cyclic.Rate (D.bits j))
    (probs : ∀ j b, R.newMass j (block C.v j b) = (r j).θ) :
    R.failure = ∏ j, 2 * (r j).θ := by
  let a := fun j x => (R.fresh j).w x * C.special j x
  calc
    _ = ∑ x : Point X, ∏ j, a j (x j) := by
      simp only [failure, Law.E, C.all_special D t full, a, prod_mul_distrib]
      rfl
    _ = ∏ j, ∑ b, a j b := (Fintype.prod_sum a).symm
    _ = _ := by
      refine prod_congr rfl fun j _ => ?_
      change (R.fresh j).E (C.special j) = _
      unfold special
      rw [Law.add]
      change R.newMass j (block C.v j true) + R.newMass j (block C.v j false) = _
      rw [probs, probs, two_mul]

end Coding

/-- (5)-(7), including exact atom masses aggregated according to their sets.
The converse construction for any such gate is Gate.realized. -/
theorem classification (m : R.Matched) (full : R.Proper) (bad : R.Fails)
    (n : Fintype.card I = 2 ^ Fintype.card J) :
    ∃ (D : R.Reading) (v : I → J → Bool) (r : ∀ j, Cyclic.Rate (D.bits j)),
      Gate D.code v ∧
      (∀ i, R.marginal i = ∏ j, (D.bits j).w (D.code i j)) ∧
      (∀ j a, (∃ b, R.S j a = block D.code j b) ∨ ∃ b, R.S j a = block v j b) ∧
      (∀ j b, R.newMass j (block D.code j b) = (D.bits j).w b - (r j).θ ∧
               R.newMass j (block v j b) = (r j).θ) ∧
      R.failure = ∏ j, 2 * (r j).θ := by
  have t : R.Tight := ⟨m,full.once,bad,n⟩
  obtain ⟨C⟩ := t.coding
  obtain ⟨D⟩ := C.reading m full.once full.twice full.original
  choose r hr using C.rates D t full.twice
  exact ⟨D,C.v,r,C.gate D full,D.prescribed,C.four_types t full.twice D,hr,
    C.exact_product D t full r (fun j b => (hr j b).2)⟩

end Replacement
end CubeTest
