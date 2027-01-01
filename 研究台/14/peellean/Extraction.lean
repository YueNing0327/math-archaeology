/-
SPDX-License-Identifier: Apache-2.0
Largest layerwise amounts of the product law. At full extraction we set
rho to nu: this makes every formula literal and avoids a zero denominator.
-/
import Ledger

open Finset
noncomputable section
namespace Peel

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

include B in
theorem available : Nonempty (Cells X) := by
  by_contra! h
  have t := B.nu_total
  simp at t

def minimizer (i : I) : Cells X :=
  (exists_min_image univ (fun c => B.Q i c / B.nu c)
    (by let _ := B.available; exact univ_nonempty)).choose

def peeled (i : I) : ℝ := B.Q i (B.minimizer i) / B.nu (B.minimizer i)

def eps : ℝ := ∑ i, B.peeled i

def keep (i : I) (c : Cells X) := B.Q i c - B.peeled i * B.nu c

def rho (c : Cells X) : ℝ :=
  if B.eps = 1 then B.nu c else (B.u c - B.eps * B.nu c) / (1-B.eps)

theorem min_ratio (i : I) (c : Cells X) : B.peeled i ≤ B.Q i c / B.nu c := by
  exact (exists_min_image univ (fun c => B.Q i c / B.nu c)
    (by let _ := B.available; exact univ_nonempty)).choose_spec.2 c (mem_univ _)

theorem peeled_nonneg (i : I) : 0 ≤ B.peeled i :=
  div_nonneg (B.feasible.nn i _) (B.nu_pos _).le

theorem min_le (i : I) (c : Cells X) : B.peeled i * B.nu c ≤ B.Q i c :=
  (le_div_iff₀ (B.nu_pos c)).mp (B.min_ratio i c)

/-- The peeling amount is the greatest common coefficient of nu in a row. -/
theorem greatest_peel (i : I) : IsGreatest {a | ∀ c, a * B.nu c ≤ B.Q i c} (B.peeled i) := by
  refine ⟨B.min_le i,fun a h => ?_⟩
  exact (le_div_iff₀ (B.nu_pos _)).mpr (h _)

theorem min_zero (i : I) (c : Cells X) (z : B.Q i c = 0) : B.peeled i = 0 :=
  ((B.min_ratio i c).trans (by simp [z])).antisymm (B.peeled_nonneg i)

/-- Compute the exact peel by separate one-coordinate minimizations.
Every axis attains its minimum, and these witnesses form one product cell. -/
theorem factor_min (i : I) :
    ∃ z : Cells X, (∀ j b, B.P i j (z j) / B.axis j (z j) ≤ B.P i j b / B.axis j b) ∧
      B.peeled i = B.p i * ∏ j, (B.P i j (z j) / B.axis j (z j)) := by
  have n (j : J) : (univ : Finset (X j)).Nonempty :=
    ⟨B.available.some j,mem_univ _⟩
  choose z _ hz using fun j => exists_min_image univ
    (fun b => B.P i j b / B.axis j b) (n j)
  have eq (x : Cells X) : B.Q i x / B.nu x =
      B.p i * ∏ j, (B.P i j (x j) / B.axis j (x j)) := by
    rw [prod_div_distrib,Q,nu,mul_div_assoc]
  refine ⟨z,fun j b => hz j b (mem_univ _),le_antisymm ?_ ?_⟩
  · rw [← eq]; exact B.min_ratio _ _
  · rw [peeled,eq]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun j _ => div_nonneg (B.hP _ _ _) (B.live j _).le)
      (fun j _ => hz j _ (mem_univ _))) (B.hp i)

theorem keep_nonneg (i : I) (c : Cells X) : 0 ≤ B.keep i c := sub_nonneg.mpr (B.min_le i c)

theorem kept_mass (i : I) : ∑ c, B.keep i c = B.p i - B.peeled i := by
  simp only [keep,sum_sub_distrib,← mul_sum,B.feasible.row,B.nu_total,mul_one]

theorem peeled_le (i : I) : B.peeled i ≤ B.p i := by
  rw [← sub_nonneg,← B.kept_mass]
  exact sum_nonneg fun _ _ => B.keep_nonneg _ _

theorem eps_range : 0 ≤ B.eps ∧ B.eps ≤ 1 :=
  ⟨sum_nonneg fun _ _ => B.peeled_nonneg _,(sum_le_sum fun _ _ => B.peeled_le _).trans B.total.le⟩

theorem eps_full (h : B.eps = 1) (i : I) : B.peeled i = B.p i :=
  (sum_eq_sum_iff_of_le (s := univ) fun i _ => B.peeled_le i).mp
    (h.trans B.total.symm) i (mem_univ _)

theorem full_product (h : B.eps = 1) (i : I) (c : Cells X) :
    B.Q i c = B.p i * B.nu c := by
  have step (x : Cells X) (_ : x ∈ univ) : B.p i * B.nu x ≤ B.Q i x :=
    B.eps_full h i ▸ B.min_le i x
  symm
  exact (sum_eq_sum_iff_of_le step).mp
    (by rw [← mul_sum,B.nu_total,mul_one,B.feasible.row]) c (mem_univ _)

theorem u_full (h : B.eps = 1) : B.u = B.nu := by
  ext c
  simp only [u,column,B.full_product h,← sum_mul,B.total,one_mul]

theorem u_floor (c : Cells X) : B.eps * B.nu c ≤ B.u c := by
  rw [eps,sum_mul]
  exact sum_le_sum fun _ _ => B.min_le _ c

theorem mix (c : Cells X) :
    B.u c = B.eps * B.nu c + (1-B.eps) * B.rho c := by
  by_cases h : B.eps = 1
  · rw [B.u_full h,h]; ring
  · rw [rho,ite_eq_right h,mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
    ring

theorem rho_nonneg (c : Cells X) : 0 ≤ B.rho c := by
  unfold rho
  split
  · exact (B.nu_pos c).le
  · exact div_nonneg (sub_nonneg.mpr (B.u_floor c)) (sub_nonneg.mpr B.eps_range.2)

private theorem sum_div {A : Type} [Fintype A] (f : A → ℝ) (z : ℝ) :
    (∑ a, f a) / z = ∑ a, f a / z := by simp only [div_eq_mul_inv,sum_mul]

theorem rho_total : ∑ c, B.rho c = 1 := by
  by_cases h : B.eps = 1
  · simp only [rho,ite_eq_left h,B.nu_total]
  · simp only [rho,ite_eq_right h,← sum_div,sum_sub_distrib,← mul_sum,
      u,B.feasible.total_mass,B.nu_total,mul_one,div_self (sub_ne_zero.mpr (Ne.symm h))]

theorem rho_axes : B.SameAxes B.rho := by
  intro j g
  by_cases h : B.eps = 1
  · simpa only [rho,ite_eq_left h] using B.nu_axes j g
  · simp only [rho,ite_eq_right h,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib,
      mul_assoc,← mul_sum,u,B.feasible.columns j g,B.nu_axes j g]
    rw [← one_sub_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm h))]

end Model
end Peel
