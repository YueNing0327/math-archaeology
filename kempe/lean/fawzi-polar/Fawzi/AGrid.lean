import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two square-grid blocks, with zero-based row-major indices. -/

noncomputable section

namespace Fawzi.A
open Matrix Finset

variable {a : ℕ}

/-- The chain starts at x; indices 1 through a² read A row by row. -/
def gridEntry (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if hk : k < a * a then
      let p : Fin a × Fin a := finProdFinEquiv.symm ⟨k, hk⟩
      A p.1 p.2
    else 0

def gridLast (A : Matrix (Fin a) (Fin a) ℝ) : ℝ := gridEntry 0 A (a * a)

def gridIndex (i j : Fin a) : ℕ := (finProdFinEquiv (i, j)).val

def gridAt (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (i j : Fin a) : ℝ :=
  gridEntry x A (gridIndex i j)

/-- The column denoted i−j in the paper, shifted by a−1. -/
def gridLabel (i j : Fin a) : Fin (2 * a - 1) := ⟨i.val + a - 1 - j.val, by omega⟩

def gridB (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    Matrix (Fin a) (Fin (2 * a - 1)) ℝ :=
  Matrix.of fun i d => ∑ j, if gridLabel i j = d then gridAt x A i j / √2 else 0

def gridC (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    Matrix (Fin a) (Fin (2 * a - 1)) ℝ :=
  Matrix.of fun j d => ∑ i, if gridLabel i j = d then gridAt x A i j / √2 else 0

def gridLower (R : Matrix (Fin a) (Fin a) ℝ) (d : Fin a → ℝ) :
    Matrix (Fin a) (Fin a) ℝ :=
  Matrix.of fun i j => if i = j then d i else if j < i then √2 * R i j else 0

def gridDiagonalR (integral : Bool) (R T : Matrix (Fin a) (Fin a) ℝ) (i : Fin a) : ℝ :=
  if integral then (R i i + T i i) / √2 else R i i

def gridDiagonalT (integral : Bool) (R T : Matrix (Fin a) (Fin a) ℝ) (i : Fin a) : ℝ :=
  if integral then (R i i - T i i) / √2 else T i i

/-- Set integral=true for §7 before the final exterior multiplication by √2. -/
def gridU (integral : Bool) (x : ℝ) (R A T : Matrix (Fin a) (Fin a) ℝ) :
    Matrix (Fin a ⊕ Fin a) ((Fin a ⊕ Fin a) ⊕ Fin (2 * a - 1)) ℝ :=
  fromCols
    (fromBlocks (gridLower R (gridDiagonalR integral R T)) (Matrix.of fun i j => A i j / √2)
      (Matrix.of fun i j => A j i / √2) (gridLower T (gridDiagonalT integral R T)))
    (fromRows (gridB x A) (gridC x A))

theorem gridEntry_next (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (i j : Fin a) :
    gridEntry x A (gridIndex i j + 1) = A i j := by
  have hk : gridIndex i j < a * a := (finProdFinEquiv (i, j)).isLt
  rw [gridEntry, dite_eq_left hk]
  change A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem gridEntry_last (ha : 0 < a) (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    gridEntry x A (a * a) = gridLast A := by
  unfold gridLast
  have hp : 0 < a * a := Nat.mul_pos ha ha
  generalize a * a = k at hp ⊢
  cases k with
  | zero => omega
  | succ k => rfl

theorem gridLast_eq (ha : 0 < a) (A : Matrix (Fin a) (Fin a) ℝ) :
    gridLast A = A ⟨a - 1, by omega⟩ ⟨a - 1, by omega⟩ := by
  let i : Fin a := ⟨a - 1, by omega⟩
  have hi : gridIndex i i + 1 = a * a := by
    change (a - 1) + a * (a - 1) + 1 = a * a
    have hd := Nat.mul_le_mul_left a ha
    rw [Nat.mul_sub, Nat.mul_one]
    rw [Nat.mul_one] at hd
    omega
  unfold gridLast
  rw [← hi, gridEntry_next]

theorem gridLabel_inj_right (i : Fin a) : Function.Injective (gridLabel i) := by
  intro j k h
  have e := congrArg Fin.val h
  simp only [gridLabel] at e
  omega

theorem gridLabel_inj_left (j : Fin a) : Function.Injective (fun i => gridLabel i j) := by
  intro i k h
  have e := congrArg Fin.val h
  simp only [gridLabel] at e
  omega

theorem gridB_apply (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (i j : Fin a) :
    gridB x A i (gridLabel i j) = gridAt x A i j / √2 := by
  simp [gridB, (gridLabel_inj_right i).eq_iff]

theorem gridC_apply (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (i j : Fin a) :
    gridC x A j (gridLabel i j) = gridAt x A i j / √2 := by
  have eq (k : Fin a) : gridLabel k j = gridLabel i j ↔ k = i :=
    (gridLabel_inj_left j).eq_iff
  simp [gridC, eq]

theorem gridAt_square_sum (ha : 0 < a) (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    (∑ i, ∑ j, gridAt x A i j ^ 2) = (∑ i, ∑ j, A i j ^ 2) + x ^ 2 - gridLast A ^ 2 := by
  let f : ℕ → ℝ := fun k => gridEntry x A (k + 1) ^ 2 - gridEntry x A k ^ 2
  have h := (finProdFinEquiv (m := a) (n := a)).sum_comp (fun k => f k.val)
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range f] at h
  change (∑ i, ∑ j, f (gridIndex i j)) = _ at h
  have hcell (i j : Fin a) : f (gridIndex i j) = A i j ^ 2 - gridAt x A i j ^ 2 := by
    simp only [f, gridEntry_next, gridAt]
  simp_rw [hcell, sum_sub_distrib] at h
  have htel : ∑ k ∈ range (a * a), f k = gridLast A ^ 2 - x ^ 2 := by
    simpa only [gridEntry_last ha, show gridEntry x A 0 = x from rfl, f] using
      sum_range_sub (fun k => gridEntry x A k ^ 2) (a * a)
  rw [htel] at h
  linarith


private theorem grid_push_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (label : ι → κ) (w : ι → ℝ) (v : κ → ℝ) :
    ∑ d, (∑ j, if label j = d then w j else 0) * v d = ∑ j, w j * v (label j) := by
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem grid_sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem grid_sqrt_div_sq (u : ℝ) : (u / √2) ^ 2 = 2⁻¹ * u ^ 2 := by
  rw [div_pow, grid_sqrt_two_sq, div_eq_inv_mul]

private theorem gridB_square_sum (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    (∑ i, ∑ d, gridB x A i d ^ 2) = 2⁻¹ * ∑ i, ∑ j, gridAt x A i j ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := grid_push_sum (gridLabel i) (fun j => gridAt x A i j / √2) (gridB x A i)
  change (∑ d, gridB x A i d * gridB x A i d) = _ at h
  simp_rw [gridB_apply, ← sq, grid_sqrt_div_sq, ← mul_sum] at h
  exact h

private theorem gridC_square_sum (x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) :
    (∑ j, ∑ d, gridC x A j d ^ 2) = 2⁻¹ * ∑ i, ∑ j, gridAt x A i j ^ 2 := by
  rw [sum_comm (f := fun i j => gridAt x A i j ^ 2), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := grid_push_sum (fun i => gridLabel i j) (fun i => gridAt x A i j / √2)
    (gridC x A j)
  change (∑ d, gridC x A j d * gridC x A j d) = _ at h
  simp_rw [gridC_apply, ← sq, grid_sqrt_div_sq, ← mul_sum] at h
  exact h

private theorem gridLower_square_sum (R : Matrix (Fin a) (Fin a) ℝ)
    (hR : R.IsSymm) (d : Fin a → ℝ) :
    (∑ i, ∑ j, gridLower R d i j ^ 2) =
      (∑ i, ∑ j, R i j ^ 2) + ∑ i, (d i ^ 2 - R i i ^ 2) := by
  have pair (i j : Fin a) :
      gridLower R d i j ^ 2 + gridLower R d j i ^ 2 =
      R i j ^ 2 + R j i ^ 2 + if i = j then 2 * (d i ^ 2 - R i i ^ 2) else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [gridLower, of_apply, h.ne, h.ne', h, not_lt.mpr h.le, ite_false, ite_true,
        mul_pow, grid_sqrt_two_sq, hR.apply i j]
      ring
    · subst j
      simp only [gridLower, of_apply, ite_true]
      ring
    · simp only [gridLower, of_apply, h.ne, h.ne', h, not_lt.mpr h.le, ite_false, ite_true,
        mul_pow, grid_sqrt_two_sq, hR.apply i j]
      ring
  have hp := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => pair i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum] at hp
  rw [sum_comm (f := fun i j => gridLower R d j i ^ 2),
    sum_comm (f := fun i j => R j i ^ 2)] at hp
  linarith

private theorem grid_diagonal_balance (integral : Bool) (R T : Matrix (Fin a) (Fin a) ℝ) :
    (∑ i, (gridDiagonalR integral R T i ^ 2 - R i i ^ 2)) +
      (∑ i, (gridDiagonalT integral R T i ^ 2 - T i i ^ 2)) = 0 := by
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  cases integral <;> simp [gridDiagonalR, gridDiagonalT, grid_sqrt_div_sq]; ring

/-- Frobenius balance (1), for either grid. -/
theorem gridU_square_sum (ha : 0 < a) (integral : Bool) (x : ℝ)
    (R A T : Matrix (Fin a) (Fin a) ℝ) (hR : R.IsSymm) (hT : T.IsSymm) :
    (∑ i, ∑ j, gridU integral x R A T i j ^ 2) =
      (∑ i, ∑ j, fromBlocks R A Aᵀ T i j ^ 2) + x ^ 2 - gridLast A ^ 2 := by
  simp only [gridU, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    fromRows_apply_inl, fromRows_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, of_apply, sum_add_distrib,
    grid_sqrt_div_sq, ← mul_sum]
  rw [gridB_square_sum, gridC_square_sum, gridAt_square_sum ha, gridLower_square_sum R hR,
    gridLower_square_sum T hT, sum_comm (f := fun i j => A j i ^ 2)]
  linarith [grid_diagonal_balance integral R T]

theorem gridEntry_add (x y : ℝ) (A B : Matrix (Fin a) (Fin a) ℝ) (k : ℕ) :
    gridEntry (x + y) (A + B) k = gridEntry x A k + gridEntry y B k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [gridEntry, Matrix.add_apply]
    split <;> simp

theorem gridEntry_smul (s x : ℝ) (A : Matrix (Fin a) (Fin a) ℝ) (k : ℕ) :
    gridEntry (s * x) (s • A) k = s * gridEntry x A k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [gridEntry, Matrix.smul_apply, smul_eq_mul]
    split <;> simp

theorem gridU_add (integral : Bool) (x x' : ℝ)
    (R A T R' A' T' : Matrix (Fin a) (Fin a) ℝ) :
    gridU integral (x + x') (R + R') (A + A') (T + T') =
      gridU integral x R A T + gridU integral x' R' A' T' := by
  ext (i | i) ((j | j) | j) <;>
    simp only [gridU, Matrix.add_apply, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl,
      fromRows_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, gridB, gridC, gridLower, gridDiagonalR, gridDiagonalT,
      gridAt, of_apply, gridEntry_add, add_div, ← sum_add_distrib]
  all_goals
    first
    | refine sum_congr rfl (fun k _ => ?_); split <;> ring
    | split_ifs <;> ring

theorem gridU_smul (integral : Bool) (s x : ℝ) (R A T : Matrix (Fin a) (Fin a) ℝ) :
    gridU integral (s * x) (s • R) (s • A) (s • T) = s • gridU integral x R A T := by
  ext (i | i) ((j | j) | j) <;>
    simp only [gridU, Matrix.smul_apply, smul_eq_mul, fromCols_apply_inl, fromCols_apply_inr,
      fromRows_apply_inl, fromRows_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, gridB, gridC, gridLower, gridDiagonalR,
      gridDiagonalT, gridAt, of_apply, gridEntry_smul, ← mul_div_assoc, mul_sum]
  all_goals
    first
    | refine sum_congr rfl (fun k _ => ?_); split <;> ring
    | split_ifs <;> ring

end Fawzi.A
