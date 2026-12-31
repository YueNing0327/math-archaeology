/-
SPDX-License-Identifier: Apache-2.0
The partial-record projection bound for an arbitrary number n+2 of visible positions.
-/
import PairFibers
import PairMarking
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U I A B C : Type*} [Fintype U]

theorem deficit_congr {g : U → B} {h : U → C}
    (e : ∀ u v, g v = g u ↔ h v = h u) : deficit g = deficit h := by
  have point (u) : block g u = block h u := by
    ext v
    rw [mem_block,mem_block,e]
  unfold deficit
  simp only [← reciprocal_sum,mass,point]

variable (T : I → U → A)

/-- The row seen only on the selected columns. -/
def project (P : Finset I) (u : U) : P → A := fun i => T i.val u

omit [Fintype U] in
lemma project_eq (P : Finset I) (u v : U) :
    project T P v = project T P u ↔ ∀ i ∈ P, T i v = T i u := by
  constructor
  · intro e i hi
    exact congrFun e ⟨i,hi⟩
  · intro e
    funext i
    exact e i.val i.property

theorem augmented (P : Finset I) (i j : I) :
    deficit (project T (insert i (insert j P))) =
      deficit (joint (project T P) (joint (T i) (T j))) := by
  apply deficit_congr
  intro u v
  simp only [project_eq,forall_mem_insert,joint,Prod.mk.injEq]
  constructor
  · rintro ⟨hi,hj,h⟩
    exact ⟨h,hi,hj⟩
  · rintro ⟨h,hi,hj⟩
    exact ⟨hi,hj,h⟩

variable [Fintype I]

def projectionMean (k : ℕ) : ℝ :=
  (∑ P ∈ layer k, occupied (project T P)) / (#(layer (I:=I) k) : ℝ)

theorem extend_eq (P : Finset I) :
    extend P (fun Q => deficit (project T Q)) =
    extensions (project T P) (fun i : ↥(Pᶜ) => T i.val) := by
  rw [extend,marked_eq]
  simp only [augmented]
  rfl

variable [Fintype A]

theorem fixed_prefix {n : ℕ} (hr : 2 ≤ Fintype.card A) (enough : n+2 ≤ Fintype.card I)
    (P : Finset I) (hP : P ∈ layer n) :
    (count A)^n * curve (count A) (count I - n) (count U / (count A)^n) *
      extend P (fun _ => 1) ≤ extend P (fun Q => deficit (project T Q)) := by
  have c := (in_layer _ _).mp hP
  have ca : count (P → A) = (count A)^n := by
    simp [count,c]
  have size : #(Pᶜ) = Fintype.card I - n := by rw [card_compl,c]
  have s : count ↥(Pᶜ) = count I - n := by
    unfold count
    rw [Fintype.card_coe,size,Nat.cast_sub (by omega)]
  have ok : 2 ≤ Fintype.card ↥(Pᶜ) := by rw [Fintype.card_coe,size]; omega
  have pr : 0 < count A := zero_lt_one.trans (Nat.one_lt_cast.mpr hr)
  have nb : 0 < count (P → A) := by rw [ca]; positivity
  have b := prefix_bound (project T P) (fun i : ↥(Pᶜ) => T i.val) ok hr nb
  rw [ca,s] at b
  rw [extend_eq,extend,marked_constant,size,Nat.cast_sub (by omega),mul_one]
  exact b

/-- Average over the actual unordered (n+2)-subsets. The inner prefix is not
    required to be typical; empty prefix classes were included in the proof. -/
theorem projection_bound {n : ℕ} (hr : 2 ≤ Fintype.card A) (enough : n+2 ≤ Fintype.card I) :
    projectionMean T (n+2) ≤ count U -
      (count A)^n * curve (count A) (count I - n) (count U / (count A)^n) := by
  have h := move_two _ _ (fixed_prefix T hr enough)
  have nz : (0:ℝ) < #(layer (I:=I) (n+2)) := by
    rw [layer,card_powersetCard,card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos enough)
  unfold deficit at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [projectionMean,div_le_iff₀ nz]
  linarith only [h]

lemma square_curve {s r : ℝ} (hr : 1 < r) (hs : 1 < s) :
    curve r s (r^2) / r^2 =
      (r-1) / (r*(r+1)) * (max 0 (s-1-r) / (s-1)) := by
  have p := zero_lt_one.trans hr
  have q := sub_pos.mpr hr
  have d := sub_pos.mpr hs
  have e : r < r^2 := by nlinarith only [q,sq_nonneg (r-1)]
  rw [curve,ite_eq_right (not_le.mpr e),raw,square_reduce hr hs,show s-r-1 = s-1-r by ring]
  rcases le_total 0 (s-1-r) with h|h
  · have nn : 0 ≤ r*(r-1)*(s-1-r)/((r+1)*(s-1)) := by positivity
    rw [max_eq_right h,max_eq_right nn]
    field_simp
  · have nn := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.le q.le) h) (mul_pos (add_pos p zero_lt_one) d).le
    rw [max_eq_left h,max_eq_left nn]
    simp

/-- When there are exactly r^(n+2) candidate rows, this is the unavoidable
    fraction of absent records, averaged uniformly over visible position sets. -/
theorem missing_fraction {n : ℕ} (hr : 2 ≤ Fintype.card A) (enough : n+2 ≤ Fintype.card I)
    (rows : Fintype.card U = (Fintype.card A)^(n+2)) :
    (count A-1) / (count A*(count A+1)) *
       (max 0 (count I-n-1-count A) / (count I-n-1)) ≤
    1 - projectionMean T (n+2) / (count A)^(n+2) := by
  have r : 1 < count A := Nat.one_lt_cast.mpr hr
  have p := zero_lt_one.trans r
  have s : 1 < count I - n := by
    unfold count
    rw [lt_sub_iff_add_lt,← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_lt]
    omega
  have m : count U = (count A)^n * (count A)^2 := by simp [count,rows,pow_add]
  have h := projection_bound T hr enough
  rw [m,mul_div_cancel_left₀ _ (pow_pos p n).ne'] at h
  rw [← square_curve r s,pow_add,le_sub_comm,div_le_iff₀ (mul_pos (pow_pos p n) (pow_pos p 2))]
  have e : (1 - curve (count A) (count I - n) (count A ^ 2) / count A ^ 2) *
      (count A ^ n * count A ^ 2) =
      count A ^ n * count A ^ 2 - count A ^ n * curve (count A) (count I - n) (count A ^ 2) := by
    field_simp
  rw [e]
  exact h

end PairDefect
