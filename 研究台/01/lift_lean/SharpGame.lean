/-
SPDX-License-Identifier: Apache-2.0
Exact shared-ticket guarantee, uniformly in all dimensions from four.
Developed with OpenAI Codex.
-/
import GameBound
import Root

open Finset PI8AProofPI8Reduction
open scoped Classical

namespace DeskLift.Cert
open DeskSeparation (Axis H)

/-- A whole table misses at least four units out of 80, even if it uses
arbitrary off-class words. This is a dual weighting, not a row count. -/
theorem miss_four (d : Decoder Axis) :
    4 ≤ ∑ i : Row, if Hit d (probe i) then 0 else cost i.val := by
  by_contra! h
  exact root d (initial d (Nat.le_of_lt_succ h))

theorem success_bound (d : Decoder Axis) :
    (∑ i : Row, if Hit d (probe i) then (cost i.val : ℝ) else 0) ≤ 76 := by
  have complement :
      (∑ i : Row, if Hit d (probe i) then cost i.val else 0) +
       (∑ i : Row, if Hit d (probe i) then 0 else cost i.val) = 80 := by
    rw [← sum_add_distrib,← totalCost]
    apply sum_congr rfl
    intro i _
    split <;> simp
  have r : (∑ i : Row, if Hit d (probe i) then cost i.val else 0) ≤ 76 := by
    have := miss_four d
    omega
  exact_mod_cast r

variable {I : Type} [Fintype I]

theorem base_bound {w : I → ℝ} {T : I → Decoder Axis} {q : ℝ}
    (nw : ∀ i, 0 ≤ w i) (g : Guarantee H T w q) :
    80 * q ≤ 76 * ∑ i, w i := by
  have total : (∑ r : Row, (cost r.val : ℝ)) = 80 := by exact_mod_cast totalCost
  calc
    80 * q = ∑ r : Row, (cost r.val : ℝ) * q := by rw [← total, sum_mul]
    _ ≤ ∑ r : Row, (cost r.val : ℝ) * ∑ i, if Hit (T i) (probe r) then w i else 0 :=
        sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (g _ (realizable r)) (by positivity))
    _ = ∑ i, (∑ r : Row, if Hit (T i) (probe r) then (cost r.val : ℝ) else 0) * w i := by
        simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
        exact sum_comm
    _ ≤ ∑ i, 76 * w i :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (success_bound (T i)) (nw i))
    _ = _ := (mul_sum ..).symm

theorem all_upper (t : ℕ) {w : I → ℝ} {T : I → Decoder (shared t).X} {q : ℝ}
    (nw : ∀ i, 0 ≤ w i) (g : Guarantee (shared t).H T w q) :
    20 * q ≤ 19 * ∑ i, w i := by
  obtain ⟨U,h⟩ := shared_upper nw t ⟨T,g⟩
  have h' := base_bound (T:=U) nw h
  linarith only [h']

/-- The model is a shared random ticket chosen independently of the row.
The encoder can select an allowed key knowing both row and ticket. -/
def Achievable (s : Spine) (q : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (T : Fin n → Decoder s.X),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ Guarantee s.H T w q

theorem value (t : ℕ) :
    IsGreatest {q : ℝ | Achievable (shared t) q} (19 / 20) := by
  constructor
  · obtain ⟨T,g⟩ := Twenty.all_lower t
    refine ⟨20,fun _ => 1/20,T,fun _ => by norm_num,by norm_num,?_⟩
    intro s hs
    have bound := div_le_div_of_nonneg_right (g s hs) (by norm_num : (0:ℝ) ≤ 20)
    rw [sum_div] at bound
    refine bound.trans_eq (sum_congr rfl ?_)
    intro i _
    split <;> simp
  · rintro q ⟨n,w,T,nw,total,g⟩
    have h := all_upper t nw g
    rw [total] at h
    linarith only [h]

end DeskLift.Cert
