/-
SPDX-License-Identifier: Apache-2.0
Adapter from finite alphabets with zero-probability atoms. The pointwise
conditions now refer only to positive-probability draws; failure means a
strictly positive probability under the entire fresh product law.
-/
import SupportAtoms
import BinaryMarginal

open Finset Function
noncomputable section
namespace CubeTest

structure Raw {J : Type} (I : Type) (X Y : J → Type)
    [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] where
  fresh : RawAxes X
  old : RawAxes Y
  S : ∀ j, X j → Finset I
  B : ∀ j, Y j → Finset I

namespace Raw
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Raw I X Y)

def trim : Replacement I (atoms R.fresh) (atoms R.old) where
  fresh := support R.fresh
  old := support R.old
  S j a := R.S j a.val
  B j b := R.B j b.val

def marginal (i : I) : ℝ :=
  ∏ j, ∑ b, (R.old j).w b * bit i (R.B j b)

def Matched : Prop := ∀ i j,
  (∑ a, (R.fresh j).w a * bit i (R.S j a)) = ∑ b, (R.old j).w b * bit i (R.B j b)

def Proper : Prop :=
  ∀ T : J → Finset I,
    (∀ j, (∃ a, 0 < (R.fresh j).w a ∧ R.S j a = T j) ∨
           ∃ b, 0 < (R.old j).w b ∧ R.B j b = T j) →
    (∃ j b, 0 < (R.old j).w b ∧ R.B j b = T j) → ∃! i, ∀ j, i ∈ T j

def failure : ℝ := ∑ x : Point X, mass R.fresh x *
  if (univ.filter fun i => ∀ j, i ∈ R.S j (x j)).card ≠ 1 then 1 else 0

omit [DecidableEq J] [Fintype I] in
theorem trim_marginal (i : I) : R.trim.marginal i = R.marginal i :=
  prod_congr rfl fun j _ => (R.old j).trim_E fun b => bit i (R.B j b)

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem trim_matched : R.trim.Matched ↔ R.Matched := by
  unfold Replacement.Matched
  have newEq (i : I) (j : J) : (R.trim.fresh j).E (fun a => bit i (R.trim.S j a)) =
      ∑ a, (R.fresh j).w a * bit i (R.S j a) := (R.fresh j).trim_E fun a => bit i (R.S j a)
  have oldEq (i : I) (j : J) : (R.trim.old j).E (fun b => bit i (R.trim.B j b)) =
      ∑ b, (R.old j).w b * bit i (R.B j b) := (R.old j).trim_E fun b => bit i (R.B j b)
  simp only [newEq, oldEq, Matched]

omit [DecidableEq J] [Fintype I] [Fintype J] [DecidableEq I] in
theorem trim_proper : R.trim.Proper ↔ R.Proper := by
  simp only [Replacement.Proper, Proper, trim, atoms, Weights.Atom, Subtype.exists,
    exists_prop]

theorem trim_fails : R.trim.Fails ↔ 0 < R.failure :=
  (event_pos R.fresh fun x =>
    (univ.filter fun i => ∀ j, i ∈ R.S j (x j)).card ≠ 1).symm

/-- Original finite-alphabet statement, with no full-support premise and
no identification of the probability of a label with that of a subset. -/
theorem threshold [Nonempty J] (p : I → ℝ) (pm : ∀ i, p i = R.marginal i)
    (m : R.Matched) (h : R.Proper) (bad : 0 < R.failure) :
    2 ^ Fintype.card J ≤ Fintype.card I ∧
    (Fintype.card I = 2 ^ Fintype.card J →
     ∃ (f : I ≃ (J → Bool)) (W : J → Law Bool), ∀ i, p i = ∏ j, (W j).w (f i j)) := by
  have ma := R.trim_matched.mpr m
  have ex := R.trim_proper.mpr h
  have nz := R.trim_fails.mpr bad
  exact ⟨R.trim.order_bound ma ex.once nz, Replacement.binary_marginal p
    (fun i => (pm i).trans (R.trim_marginal i).symm) ma ex nz⟩

end Raw
end CubeTest
