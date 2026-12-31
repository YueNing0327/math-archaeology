/- SPDX-License-Identifier: Apache-2.0
    Exact memory cost of a homogeneous response from simultaneous rank certificates. -/
import Hidden
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.List.OfFn

noncomputable section
open scoped Classical
namespace WordProbe
open Module
variable {V : Type*} {T : List V → ℚ} {b : List ℕ}

/-- A state space with one summand per interior cut. -/
abbrev BlockSpace (b : List ℕ) := (i : Fin b.length) → Fin (b.get i) → ℚ

theorem block_cost (b : List ℕ) : finrank ℚ (BlockSpace b) = b.sum := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Fintype.card_fin]
  rw [← List.sum_ofFn,List.ofFn_get]

/-- The entire tensor is supported on words of the indicated length. -/
def Only (T : List V → ℚ) (n : ℕ) : Prop := ∀ w : List V, T w ≠ 0 → w.length = n

/-- Joint realization. At a fixed length no interactions between different
    cuts need to be posited when constructing a hidden response. -/
def build (supp : Only T (b.length+1))
    (caps : ∀ i : Fin b.length, AtMost T (i.val+1) (b.length-i.val) (b.get i)) :
    Hidden V (BlockSpace b) T := by
  unfold AtMost at caps
  choose f g H using caps
  let load := fun (u : List V) (i : Fin b.length) (j : Fin (b.get i)) =>
    if u.length = i.val+1 then f i j u else 0
  let read : List V → BlockSpace b →ₗ[ℚ] ℚ := fun v =>
    { toFun := fun x => ∑ i : Fin b.length,
                    if v.length = b.length-i.val then
                      ∑ j : Fin (b.get i), x i j * g i j v else 0
      map_add' := by
        intro x y
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split
        · simp [add_mul,Finset.sum_add_distrib]
        · simp
      map_smul' := by
        intro s x
        simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split
        · simp [mul_assoc,Finset.mul_sum]
        · simp }
  refine ⟨load,read,?_⟩
  intro u v hu hv
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,load]
  by_cases d : u.length + v.length = b.length+1
  · let i : Fin b.length := ⟨u.length-1,by omega⟩
    have ui : u.length = i.val+1 := by dsimp [i]; omega
    have vi : v.length = b.length-i.val := by omega
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [vi,ui,ite_true]
      exact H i u v ui vi
    · intro j _ diff
      have e : v.length ≠ b.length-j.val := by
        intro a
        exact diff (Fin.ext (by omega))
      simp [e]
  · have zero : T (u++v) = 0 := by
      by_contra nz
      exact d (by simpa using supp _ nz)
    rw [zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : v.length = b.length-i.val
    · have bad : u.length ≠ i.val + 1 := by omega
      simp [bad]
    · simp [h]

end WordProbe
