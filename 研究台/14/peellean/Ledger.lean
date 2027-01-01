/-
SPDX-License-Identifier: Apache-2.0
Conditional entropy ledger. Every coupling matching the prescribed tables
has the same score against log(Q/nu), even when some entries are zero.
-/
import Marginals

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  {B : Model I X} {R : Table I X}

theorem Fits.log_ratio (h : B.Fits R) (i : I) (c : Cells X) :
    R i c * (Real.log (B.Q i c) - Real.log (B.nu c)) =
    R i c * (Real.log (B.p i) +
      ∑ j, (Real.log (B.P i j (c j)) - Real.log (B.axis j (c j)))) := by
  by_cases z : R i c = 0
  · simp [z]
  have hp := h.support z
  have t := fun j (_ : j ∈ univ) => hp.2 j
  rw [Q,nu,Real.log_mul hp.1 (prod_ne_zero_iff.mpr t),Real.log_prod t,
      Real.log_prod (f := fun j => B.axis j (c j)) (fun j _ => (B.live j (c j)).ne'),sum_sub_distrib]
  ring

theorem Fits.fixed_score (h : B.Fits R) :
    (∑ i, ∑ c, R i c * (Real.log (B.Q i c) - Real.log (B.nu c))) = - B.eta := by
  simp only [h.log_ratio, mul_add, sum_add_distrib, ← sum_mul, h.row]
  unfold eta ent information
  rw [neg_sub,sub_neg_eq_add, add_comm]
  congr 1
  rw [sum_comm (f := fun j i => B.p i * divg (B.P i j) (B.axis j))]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact h.test i j (fun a => Real.log (B.P i j a) - Real.log (B.axis j a))

/-- PairOracle (8). The second divergence is over the full joint table. -/
theorem ledger (h : B.Fits R) :
    conditional R - B.eta =
      divg (column R) B.nu - ∑ i, divg (R i) (B.Q i) := by
  have t : ∑ c, column R c * Real.log (B.nu c) =
      ∑ i, ∑ c, R i c * Real.log (B.nu c) := by
    unfold column
    simp only [sum_mul]
    rw [sum_comm]
  rw [sub_eq_add_neg, ← h.fixed_score]
  simp only [conditional,ent,divg,term,mul_sub,sum_sub_distrib,sum_neg_distrib]
  rw [t]
  ring

theorem reference (B : Model I X) : conditional B.Q - B.eta = divg B.u B.nu := by
  rw [ledger B.feasible]
  simp [divg,u]

theorem Fits.positive_column (h : B.Fits R) {i : I} {c : Cells X}
    (p : 0 < R i c) : 0 < column R c :=
  p.trans_le (single_le_sum (fun a _ => h.nn a c) (mem_univ i))

/-- Cross-entropy upper bound, allowing a non-normalized subprobability
vector on each cell and requiring positivity only where R is positive. -/
theorem Fits.score_bound (h : B.Fits R) (a : Table I X)
    (nn : ∀ i c, 0 ≤ a i c) (sub : ∀ c, (∑ i, a i c) ≤ 1)
    (pos : ∀ i c, 0 < R i c → 0 < a i c) :
    conditional R ≤ -∑ i, ∑ c, R i c * Real.log (a i c) := by
  have cell (c : Cells X) :
      (∑ i, R i c * Real.log (a i c)) ≤
        (∑ i, R i c * Real.log (R i c)) - column R c * Real.log (column R c) := by
    let z := column R c
    have nz : 0 ≤ z := sum_nonneg (fun i _ => h.nn i c)
    have point (i : I) : R i c - z * a i c ≤ R i c * Real.log (R i c) -
        R i c * Real.log z - R i c * Real.log (a i c) := by
      have r := h.nn i c
      have ac (e : 0 < R i c) : 0 < z * a i c := mul_pos (h.positive_column e) (pos i c e)
      have t := gap r (mul_nonneg nz (nn i c)) ac
      by_cases q : R i c = 0
      · simpa [q] using t
      have p := lt_of_le_of_ne r (Ne.symm q)
      rw [term,Real.log_mul (h.positive_column p).ne' (pos i c p).ne'] at t
      dsimp [z] at *
      linarith only [t]
    have t := sum_le_sum (s := univ) (fun i _ => point i)
    simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at t
    have q := mul_le_of_le_one_right nz (sub c)
    change z - _ ≤ ((∑ i, R i c * Real.log (R i c)) - z * Real.log z) - _ at t
    exact le_of_sub_nonneg ((sub_nonneg.mpr q).trans t)
  have t := sum_le_sum (s := univ) (fun c _ => cell c)
  rw [sum_sub_distrib,sum_comm,sum_comm (f := fun c i => R i c * Real.log (R i c))] at t
  simp only [conditional,ent,sum_neg_distrib]
  linarith only [t]

theorem Fits.upper (h : B.Fits R) : conditional R ≤ ent B.p := by
  apply (h.score_bound (fun i _ => B.p i) (fun i _ => B.hp i) (fun _ => B.total.le)
    (fun i _ e => lt_of_le_of_ne (B.hp i) (h.support e.ne').1.symm)).trans
  simp only [← sum_mul,h.row,ent,le_refl]

end Model
end Peel
