/-
SPDX-License-Identifier: Apache-2.0
From pointwise unique parameters to a global chart, and back.
-/
import Conjectures.Liuxiv.PairChart
import Conjectures.LanglandsBridges.DanusPairedNilpotentChart

namespace DeskChart

section General
variable {X Y : Type*} {F : X → Y} {P : Y → Prop}

theorem unique_of_global
    (inj : Function.Injective F) (sur : Set.range F = {y | P y}) (y : Y) :
    P y ↔ ∃! x : X, y = F x := by
  constructor
  · intro hy
    have mem : y ∈ Set.range F := by rw [sur]; exact hy
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,hx.symm,fun a h => inj (h.symm.trans hx.symm)⟩
  · rintro ⟨x,rfl,_⟩
    have mem : F x ∈ Set.range F := ⟨x,rfl⟩
    rw [sur] at mem
    exact mem

theorem global_of_unique
    (lands : ∀ x, P (F x)) (u : ∀ y : Y, P y ↔ ∃! x : X, y = F x) :
    Function.Injective F ∧ Set.range F = {y | P y} := by
  constructor
  · intro a b h
    exact ((u _).mp (lands a)).unique rfl h
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact lands x
    · intro yP
      obtain ⟨x,hx,_⟩ := (u _).mp yP
      exact ⟨x,hx.symm⟩

theorem chart_equivalence :
    (Function.Injective F ∧ Set.range F = {y | P y}) ↔
    (∀ x, P (F x)) ∧ (∀ y, P y ↔ ∃! x : X, y = F x) := by
  constructor
  · rintro ⟨inj,sur⟩
    refine ⟨?_,unique_of_global inj sur⟩
    intro x
    have m : F x ∈ Set.range F := ⟨x,rfl⟩
    rw [sur] at m
    exact m
  · exact fun h => global_of_unique h.1 h.2

/-- The pointwise iff on its own says nothing about fibres of size ≥ 2 off target. -/
theorem missing_landing :
    (∀ y : Bool, False ↔ ∃! x : Bool, y = (fun _ : Bool => false) x) ∧
    ¬ Function.Injective (fun _ : Bool => false) := by
  constructor
  · intro y
    refine ⟨False.elim,?_⟩
    rintro ⟨x,h,u⟩
    exact Bool.false_ne_true ((u false h).trans (u true h).symm)
  · intro h
    exact Bool.false_ne_true (h (a₁:=false) (a₂:=true) rfl)
end General

abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
def chart {K : Type} [Field K] (z : K × K) : Mat K :=
  !![z.1*z.2, z.1^2; z.2^2, z.1*z.2]

variable {K : Type} [Field K]

theorem chart_zero : chart (0 : K × K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chart]

theorem chart_scale (a : K) (z : K × K) :
    chart (a • z) = a^2 • chart z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chart] <;> ring

variable [CharP K 2]

/-- Computing the landing condition does not require algebraic closure. -/
theorem lands (z : K × K) : chart z ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chart,pow_two, Matrix.mul_apply,Fin.sum_univ_two] <;>
    apply CharTwo.add_eq_zero.mpr <;> ring

variable [IsAlgClosed K]

theorem liuxiv_to_bridges :
    Function.Injective (@chart K _) ∧ Set.range (@chart K _) = {C | C ^ 2 = 0} :=
  global_of_unique (P:=fun C => C ^ 2 = 0) lands Conjectures.Liuxiv.PairChart

theorem bridges_to_liuxiv (C : Mat K) :
    C ^ 2 = 0 ↔ ∃! z : K × K, C = chart z :=
  unique_of_global (P:=fun B => B ^ 2 = 0)
    (Conjectures.LanglandsBridges.DanusPairedNilpotentChart K).1
    (Conjectures.LanglandsBridges.DanusPairedNilpotentChart K).2 C

end DeskChart
