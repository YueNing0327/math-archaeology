/-
SPDX-License-Identifier: Apache-2.0
Reflection j ↦ Q-j gives a second, distinct contributing class at the
same strict interior phase. No modular search or primality is needed.
-/
import RadiusAsymptotic

open Finset
noncomputable section
namespace RadiusPhase

variable {β L : ℝ} {P Q : ℕ} {keep : Prop}

theorem twice_seed_lt (q : 0 < Q) (rat : β*Q = P) (l : 1/10 < β) (h : β < 1/8) :
    2*seedIndex β < Q := by
  have bp : 0 < β := by linarith
  have p : 0 < (P:ℝ) := rat ▸ mul_pos bp (Nat.cast_pos.mpr q)
  have one : (1:ℝ) ≤ P := Nat.one_le_cast.mpr (Nat.cast_pos.mp p)
  have eight : 8 < (Q:ℝ) := by
    linarith only [one,rat,mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr q)]
  have k : ⌊9*β⌋₊ < 2 :=
    (Nat.floor_lt (by positivity : 0 ≤ 9*β)).mpr (by push_cast; linarith)
  have big : 8 < Q := by exact_mod_cast eight
  unfold seedIndex seedHeight
  omega

theorem reflected_gap {j : ℕ} (d : ℕ) (rat : β*Q = P) (short : 2*j ≤ Q) :
    gap β (Q-j) (d+P*(Q-2*j)) = gap β j d := by
  have s : j ≤ Q := by omega
  unfold gap
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub short,Nat.cast_sub s,Nat.cast_mul,Nat.cast_ofNat,
    ← rat]
  ring

theorem two_classes (q : 0 < Q) (rat : β*Q = P) (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) (keep : Prop) :
    2 ≤ #(classes β L Q keep) := by
  let j := seedIndex β
  let d := seedHeight β
  let c := (j,d)
  let u := (Q-j,d+P*(Q-2*j))
  have jp : 0 < j := index_pos β
  have short : 2*j < Q := twice_seed_lt q rat l h
  have bp : 0 < β := by linarith
  have eq : gap β u.1 u.2 = phase β := reflected_gap d rat short.le
  obtain ⟨pos,b⟩ := seed_window l h above
  have lp := pos.trans b
  have m : c ∈ classes β L Q keep := (class_iff bp lp).mpr
    ⟨seed_lt_period q rat l h,pos,Or.inl b⟩
  have m' : u ∈ classes β L Q keep := (class_iff bp lp).mpr
    ⟨show Q-j < Q by omega,pos.trans_eq eq.symm,Or.inl (eq.trans_lt b)⟩
  have ne : c ≠ u := by
    intro e
    have h : j = Q-j := congrArg Prod.fst e
    omega
  have sub : ({c,u} : Finset (ℕ × ℕ)) ⊆ classes β L Q keep := by
    intro x hx
    rcases mem_insert.mp hx with a|a
    · exact a.symm ▸ m
    · exact (mem_singleton.mp a).symm ▸ m'
  simpa [ne] using card_le_card sub

theorem two_rate (q : 0 < Q) (rat : β*Q = P) (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) (keep : Prop) :
    2 / (Q*√β) ≤ coefficient β L Q keep := by
  unfold coefficient
  exact div_le_div_of_nonneg_right (by exact_mod_cast two_classes q rat l h above keep)
    (by positivity)

end RadiusPhase
