/-
SPDX-License-Identifier: Apache-2.0
Known data: a prior and one finite kernel per coordinate. No independence
of the observed coordinates is assumed. Rows of zero prior are harmless.
-/
import LogSum

open Finset
noncomputable section
namespace Peel

abbrev Cells {J : Type} (X : J → Type) := ∀ j, X j
abbrev Table (I : Type) {J : Type} (X : J → Type) := I → Cells X → ℝ

structure Model (I : Type) [Fintype I] {J : Type} (X : J → Type)
    [∀ j, Fintype (X j)] where
  p : I → ℝ
  hp : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  P : I → ∀ j, X j → ℝ
  hP : ∀ i j a, 0 ≤ P i j a
  norm : ∀ i j, ∑ a, P i j a = 1
  live : ∀ j a, 0 < ∑ i, p i * P i j a

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]

def column (R : Table I X) (c : Cells X) : ℝ := ∑ i, R i c

def conditional (R : Table I X) : ℝ := (∑ i, ent (R i)) - ent (column R)

theorem product_test (K : ∀ j, X j → ℝ) (h : ∀ j, ∑ a, K j a = 1)
    (j : J) (g : X j → ℝ) :
    (∑ c : Cells X, (∏ l, K l (c l)) * g (c j)) = ∑ a, K j a * g a := by
  let f := fun l a => K l a * if e : l = j then g (e ▸ a) else 1
  calc
    _ = ∑ c : Cells X, ∏ l, f l (c l) := by
      refine sum_congr rfl fun c _ => ?_
      simp only [f,prod_mul_distrib]
      congr 1
      rw [prod_eq_single j] <;> simp_all
    _ = ∏ l, ∑ a, f l a := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [prod_eq_single j]
      · simp [f]
      · intro l _ ne
        simp [f,ne,h]
      · simp

namespace Model
variable (B : Model I X)

def axis (j : J) (a : X j) : ℝ := ∑ i, B.p i * B.P i j a

def nu (c : Cells X) : ℝ := ∏ j, B.axis j (c j)

def Q : Table I X := fun i c => B.p i * ∏ j, B.P i j (c j)

def u : Cells X → ℝ := column B.Q

def information (j : J) : ℝ := ∑ i, B.p i * divg (B.P i j) (B.axis j)

def eta := ent B.p - ∑ j, B.information j

/-- Matching all single-coordinate tables, expressed as linear tests. -/
structure Fits (R : Table I X) : Prop where
  nn : ∀ i c, 0 ≤ R i c
  row : ∀ i, ∑ c, R i c = B.p i
  test : ∀ i j (g : X j → ℝ),
    (∑ c, R i c * g (c j)) = B.p i * ∑ a, B.P i j a * g a

def SameAxes (v : Cells X → ℝ) : Prop :=
  ∀ j (g : X j → ℝ), (∑ c, v c * g (c j)) = ∑ a, B.axis j a * g a

omit [Fintype J] [DecidableEq J] in
theorem axis_total (j : J) : ∑ a, B.axis j a = 1 := by
  unfold axis
  rw [sum_comm]
  simp only [← mul_sum, B.norm,mul_one,B.total]

omit [DecidableEq J] in
theorem nu_pos (c : Cells X) : 0 < B.nu c := prod_pos fun _ _ => B.live _ _

theorem nu_total : ∑ c, B.nu c = 1 := by
  rw [show ∑ c, B.nu c = ∏ j, ∑ a, B.axis j a from (Fintype.prod_sum _).symm]
  simp [B.axis_total]

theorem nu_axes : B.SameAxes B.nu := product_test B.axis B.axis_total

theorem feasible : B.Fits B.Q := by
  constructor
  · exact fun i c => mul_nonneg (B.hp i) (prod_nonneg fun _ _ => B.hP _ _ _)
  · intro i
    simp only [Q,← mul_sum, ← Fintype.prod_sum (B.P i),B.norm,prod_const_one,mul_one]
  · intro i j g
    simp only [Q,mul_assoc,← mul_sum]
    rw [product_test (B.P i) (B.norm i)]

variable {B} {R : Table I X}

theorem Fits.total_mass (h : B.Fits R) : ∑ c, column R c = 1 := by
  unfold column
  rw [sum_comm]
  simp only [h.row,B.total]

theorem Fits.columns (h : B.Fits R) : B.SameAxes (column R) := by
  intro j g
  simp only [column,axis,sum_mul]
  rw [sum_comm,sum_comm (f := fun a i => B.p i * B.P i j a * g a)]
  exact sum_congr rfl fun i _ => by rw [h.test, mul_sum]; simp only [mul_assoc]

theorem Fits.cell (h : B.Fits R) (i : I) (j : J) (a : X j) [DecidableEq (X j)] :
    (∑ c, if c j = a then R i c else 0) = B.p i * B.P i j a := by
  simpa [mul_ite] using h.test i j (fun b => if b = a then 1 else 0)

theorem fits_iff_cells [∀ j, DecidableEq (X j)] :
    B.Fits R ↔ (∀ i c, 0 ≤ R i c) ∧ (∀ i, ∑ c, R i c = B.p i) ∧
      ∀ i j (a : X j), (∑ c, if c j = a then R i c else 0) = B.p i * B.P i j a := by
  refine ⟨fun h => ⟨h.nn,h.row,fun i j a => h.cell i j a⟩, ?_⟩
  rintro ⟨nn,row,cell⟩
  refine ⟨nn,row,fun i j g => ?_⟩
  rw [mul_sum]
  simp only [← mul_assoc,← cell, sum_mul]
  rw [sum_comm]
  simp

theorem Fits.support (h : B.Fits R) {i : I} {c : Cells X} (r : R i c ≠ 0) :
    B.p i ≠ 0 ∧ ∀ j, B.P i j (c j) ≠ 0 := by
  classical
  have pos := lt_of_le_of_ne (h.nn i c) r.symm
  constructor
  · rw [← h.row]
    exact (pos.trans_le (single_le_sum (fun a _ => h.nn i a) (mem_univ c))).ne'
  · intro j
    have z : 0 < B.p i * B.P i j (c j) := by
      rw [← h.cell]
      exact sum_pos' (fun a _ => by split; exact h.nn i a; exact le_rfl)
        ⟨c,mem_univ _,by simpa using pos⟩
    exact right_ne_zero_of_mul z.ne'

theorem Fits.ac (h : B.Fits R) {i : I} {c : Cells X} (r : R i c ≠ 0) :
    B.Q i c ≠ 0 :=
  mul_ne_zero (h.support r).1 (prod_ne_zero_iff.mpr fun j _ => (h.support r).2 j)

end Model
end Peel
