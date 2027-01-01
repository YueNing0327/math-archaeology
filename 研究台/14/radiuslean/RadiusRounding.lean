/-
SPDX-License-Identifier: Apache-2.0
The exact coefficient in fractional-part notation, including critical ties.
There is no truncation of the number of heights per residue.
-/
import RadiusReflection

open Finset
open scoped Classical
noncomputable section
namespace RadiusPhase

/-- Greatest admissible nonnegative integral height below a positive upper
    endpoint. Excluding an integral endpoint lowers the answer by one. -/
def rounded (keep : Prop) (x : ℝ) : ℕ := if keep then ⌊x⌋₊ else ⌈x⌉₊ - 1

theorem le_rounded {x : ℝ} (p : 0 < x) (d : ℕ) (keep : Prop) :
    d ≤ rounded keep x ↔ (d:ℝ) < x ∨ (d:ℝ) = x ∧ keep := by
  by_cases h : keep
  · rw [rounded,ite_eq_left h,Nat.le_floor_iff p.le]
    simp only [h,and_true,le_iff_lt_or_eq]
  · rw [rounded,ite_eq_right h]
    have a := Nat.ceil_pos.mpr p
    simp only [h,and_false,or_false,← Nat.lt_ceil]
    omega

theorem tie_rule {x : ℝ} (p : 0 < x) (keep : Prop) :
    rounded keep x = ⌊x⌋₊ - if ¬keep ∧ ∃ m : ℕ, (m:ℝ) = x then 1 else 0 := by
  by_cases h : keep
  · simp [rounded,h]
  by_cases z : ∃ m : ℕ, (m:ℝ) = x
  · obtain ⟨m,rfl⟩ := z
    simp [rounded,h]
  have low : (⌊x⌋₊:ℝ) < x :=
    lt_of_le_of_ne (Nat.floor_le p.le) (fun e => z ⟨_,e⟩)
  have top : x ≤ (↑(⌊x⌋₊+1) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have a := (Nat.lt_ceil.mpr low)
  have b := (Nat.ceil_le.mpr top)
  simp only [rounded,h,z,not_false_eq_true,and_false,ite_false]
  omega

theorem subtract_base {x L : ℝ} (p : 0 ≤ x) (lp : 0 < L) (keep : Prop) :
    rounded keep (x+L) - ⌊x⌋₊ = rounded keep (Int.fract x + L) := by
  have h : x+L = Int.fract x + L + (⌊x⌋₊:ℝ) := by
    have e := Int.fract_add_floor x
    rw [← Int.natCast_floor_eq_floor p,Int.cast_natCast] at e
    linarith only [e]
  have t := add_pos_of_nonneg_of_pos (Int.fract_nonneg x) lp
  rw [h]
  by_cases k : keep
  · rw [rounded,rounded,ite_eq_left k,ite_eq_left k,Nat.floor_add_natCast t.le]
    omega
  · rw [rounded,rounded,ite_eq_right k,ite_eq_right k,Nat.ceil_add_natCast t.le]
    omega

variable {β L : ℝ} {Q : ℕ} {keep : Prop}

theorem height_interval (bp : 0 < β) (lp : 0 < L) {j : ℕ} (hj : j < Q) :
    (range (⌊β*(Q:ℝ)^2+L+1⌋₊+1)).filter
      (fun d => 0 < gap β j d ∧ Accept L keep (gap β j d)) =
      Ioc ⌊β*(j:ℝ)^2⌋₊ (rounded keep (β*(j:ℝ)^2 + L)) := by
  have a : 0 ≤ β*(j:ℝ)^2 := by positivity
  ext d
  rw [mem_filter,mem_Ioc,Nat.floor_lt a,le_rounded (add_pos_of_nonneg_of_pos a lp)]
  have e : Accept L keep (gap β j d) ↔
      (d:ℝ) < β*(j:ℝ)^2 + L ∨ (d:ℝ) = β*(j:ℝ)^2 + L ∧ keep := by
    unfold Accept gap
    rw [sub_lt_iff_lt_add',sub_eq_iff_eq_add']
  constructor
  · exact fun h => ⟨sub_pos.mp h.2.1,e.mp h.2.2⟩
  · rintro ⟨x,y⟩
    have b := e.mpr y
    have m := candidate_mem (c:=(j,d)) bp lp hj (b.le.trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨(mem_product.mp m).2,sub_pos.mpr x,b⟩

theorem phase_count (bp : 0 < β) (lp : 0 < L) (Q : ℕ) (keep : Prop) :
    #(classes β L Q keep) =
      ∑ j ∈ range Q, rounded keep (Int.fract (β*(j:ℝ)^2) + L) := by
  let pred := fun c : ℕ × ℕ => 0 < gap β c.1 c.2 ∧ Accept L keep (gap β c.1 c.2)
  have e := sum_boole (R:=ℕ) pred (candidates β L Q)
  rw [Nat.cast_id] at e
  refine e.symm.trans ?_
  rw [candidates,sum_product]
  apply sum_congr rfl
  intro j hj
  simp only [pred,sum_boole,Nat.cast_id]
  rw [height_interval bp lp (mem_range.mp hj),Nat.card_Ioc]
  exact subtract_base (by positivity) lp keep

end RadiusPhase
