/-
SPDX-License-Identifier: Apache-2.0
The weights on the four allowable sets, including the endpoint at which
one of the direct alternatives can disappear.
-/
import FourTypes
import Construction
import NoisyTransfer

open Finset Function
noncomputable section
namespace CubeTest
namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  {R : Replacement I X Y}

def Reading.bits (D : R.Reading) (j : J) : Law Bool := (R.old j).push _ (D.onto j)

def newMass (R : Replacement I X Y) (j : J) (A : Finset I) : ℝ :=
  (R.fresh j).E fun a => if R.S j a = A then 1 else 0

omit [DecidableEq J] [Fintype J] [Fintype I] in
theorem Reading.direct (D : R.Reading) (j : J) (i : I) :
    (R.old j).E (fun b => bit i (R.B j b)) = (D.bits j).w (D.code i j) := by
  simp only [bit,D.reads,bits,Law.push]

omit [DecidableEq J] [Fintype I] in
theorem Reading.prescribed (D : R.Reading) (i : I) :
    R.marginal i = ∏ j, (D.bits j).w (D.code i j) :=
  prod_congr rfl fun j _ => D.direct j i

namespace Coding
variable (C : R.Coding) (D : R.Reading)

theorem opposite_bits (o : R.Once) {i u : I} (v : C.v u = C.v i) (h : u ≠ i) (j : J) :
    D.code u j ≠ D.code i j := by
  intro e
  obtain ⟨b,hb⟩ := D.onto j (D.code i j)
  apply h
  exact (C.old_one o j b (C.v i)).unique
    ⟨(D.reads _ _ _).mpr (e.trans hb.symm), fun l _ => congrFun v l⟩
    ⟨(D.reads _ _ _).mpr hb.symm, fun _ _ => rfl⟩

variable [Nontrivial J]

theorem all_cells (o : R.Once) (j : J) (b d : Bool) :
    ∃ i, D.code i j = b ∧ C.v i j = d := by
  obtain ⟨l,ne⟩ := exists_ne j
  obtain ⟨i,⟨_,hv⟩,_⟩ := C.old_one o l (R.old l).available.some (fun _ => d)
  have g : C.v i j = d := hv j ne.symm
  by_cases h : D.code i j = b
  · exact ⟨i,h,g⟩
  obtain ⟨u,nu,v⟩ := C.mate i
  have q := C.opposite_bits D o v nu j
  have diff (a x y : Bool) (h₁ : x ≠ a) (h₂ : y ≠ a) : x = y := by
    cases a <;> simp_all only [ne_eq, Bool.not_eq_true, Bool.not_eq_false]
  exact ⟨u,diff _ _ _ q (Ne.symm h),(congrFun v j).trans g⟩

theorem distinct (o : R.Once) (j : J) (b d : Bool) :
    block D.code j b ≠ block C.v j d := by
  intro e
  obtain ⟨i,hi,hd⟩ := C.all_cells D o j b (!d)
  have q := (in_block _ _ _ _).mpr hi
  rw [e,in_block,hd] at q
  exact (Bool.not_eq_self _).mp q

theorem mass_split (t : R.Tight) (two : R.Twice) (j : J) (b d : Bool) :
    R.newMass j (block D.code j b) + R.newMass j (block C.v j d) = (D.bits j).w b := by
  obtain ⟨i,hi,hd⟩ := C.all_cells D t.once j b d
  have eq : (R.old j).E (fun u => bit i (R.B j u)) = (D.bits j).w b := by
    rw [D.direct,hi]
  rw [← eq, ← t.matched, newMass, newMass, ← Law.add]
  apply congrArg (R.fresh j).E
  ext a
  have g : i ∈ R.S j a ↔ R.S j a = block D.code j b ∨ R.S j a = block C.v j d := by
    constructor
    · intro h
      rcases C.four_types t two D j a with ⟨u,e⟩|⟨u,e⟩
      · rw [e,in_block,hi] at h
        exact Or.inl (h.symm ▸ e)
      · rw [e,in_block,hd] at h
        exact Or.inr (h.symm ▸ e)
    · rintro (e|e)
      · rw [e,in_block]; exact hi
      · rw [e,in_block]; exact hd
  have z : R.S j a = block D.code j b → R.S j a ≠ block C.v j d :=
    fun h h' => C.distinct D t.once j b d (h.symm.trans h')
  simp only [bit,g]
  by_cases h : R.S j a = block D.code j b
  · rw [ite_eq_left h, ite_eq_right (z h), ite_eq_left (Or.inl h), add_zero]
  · simp [h]

omit [DecidableEq J] [Nontrivial J] in
theorem positive_special (j : J) (d : Bool) : 0 < R.newMass j (block C.v j d) := by
  obtain ⟨x,hx,_⟩ := C.face (fun _ => d)
  exact Law.positive _ (fun _ => by split <;> norm_num)
    ⟨x j,by rw [C.location hx]; simp⟩

/-- Formula (6). Recover the common rate from equal appearances, rather
than assuming any a priori symmetry of the two special atoms. -/
theorem rates (t : R.Tight) (two : R.Twice) (j : J) :
    ∃ r : Cyclic.Rate (D.bits j), ∀ b,
      R.newMass j (block D.code j b) = (D.bits j).w b - r.θ ∧
      R.newMass j (block C.v j b) = r.θ := by
  let θ := R.newMass j (block C.v j false)
  have cap (b : Bool) : θ ≤ (D.bits j).w b := by
    rw [← C.mass_split D t two j b false]
    exact le_add_of_nonneg_left (Law.nonneg _ fun _ => by split <;> norm_num)
  refine ⟨⟨θ,C.positive_special j false,cap⟩,fun b => ?_⟩
  change _ = _ - θ ∧ _ = θ
  unfold θ
  constructor <;> linarith only [C.mass_split D t two j b false, C.mass_split D t two j b b]

end Coding
end Replacement
end CubeTest
