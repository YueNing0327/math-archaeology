/-
SPDX-License-Identifier: Apache-2.0
Obstructions to attaining the active bound, including the range beyond r².
-/
import PairDesign

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype A] [Fintype I]

variable (T : I → U → A)

/-- The independent cardinality obstruction. Useful when the quadratic clips to zero. -/
theorem pigeonhole (hs : 1 < count I) : count U - (count A)^2 ≤ meanDefect T := by
  have h : off (fun _ _ : I => count U - (count A)^2) ≤ pairTotal T := by
    apply off_mono
    intro i j
    have e := occupied_le_symbols (joint (T i) (T j))
    have m : count (A × A) = (count A)^2 := by simp [count,Fintype.card_prod,sq]
    rw [m] at e
    exact sub_le_sub_left e _
  rw [off_constant,mul_comm] at h
  exact (le_div_iff₀ (mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs))).mpr h

/-- The symbol block size and agreement rate are integers, and in the active range
    this is necessary for equality. -/
theorem arithmetic (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card A ≤ Fintype.card U)
    (active : count A*(count U-1) ≤ count I*(count U-count A))
    (eq : meanDefect T = max 0
        (count I * (count U - count A)^2 / (count A * (count U - 1))
          - (count U - count A)) / (count I - 1)) :
    Fintype.card A ∣ Fintype.card U ∧
    Fintype.card A * (Fintype.card U - 1) ∣
      Fintype.card I * (Fintype.card U - Fintype.card A) := by
  have s : 1 < count I := Nat.one_lt_cast.mpr hs
  have p : 1 < count A := Nat.one_lt_cast.mpr hr
  have small : count A ≤ count U := Nat.cast_le.mpr hm
  have m := p.trans_le small
  have r := zero_lt_one.trans p
  obtain ⟨bal,reg,_⟩ := (equality_iff T s r m small (alphabet_budget T) active).mp eq
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card U by omega)
  obtain ⟨v,_,ne⟩ := exists_mem_ne (s:=(univ : Finset U)) (by rw [card_univ]; omega) u
  constructor
  · refine ⟨#(block (T i) u),?_⟩
    have h := (div_eq_iff r.ne').mp (bal i u).symm
    rw [mul_comm] at h
    apply (Nat.cast_inj (R:=ℝ)).mp
    rw [Nat.cast_mul]
    exact h
  · refine ⟨#(univ.filter fun j => T j v = T j u),?_⟩
    have h : count I * (count U - count A) =
        count A * (count U - 1) * agreements T u v := by
      have n := sub_pos.mpr m
      rw [reg u v ne.symm]
      field_simp
    apply (Nat.cast_inj (R:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ Fintype.card U by omega),Nat.cast_one]
    exact h

/-- Past r² every pair projection must collide. Equality would then identify
    *all* column partitions, giving a row-agreement count larger than required. -/
theorem strict_tall (hs : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A)
    (hm : (Fintype.card A)^2 < Fintype.card U) :
    max 0 (count I * (count U - count A)^2 / (count A * (count U - 1))
      - (count U - count A)) / (count I - 1) < meanDefect T := by
  have s : 1 < count I := Nat.one_lt_cast.mpr hs
  have p : 1 < count A := Nat.one_lt_cast.mpr hr
  have r := zero_lt_one.trans p
  have small : Fintype.card A ≤ Fintype.card U := by
    rw [sq] at hm
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) hm.le
  have a : count A ≤ count U := Nat.cast_le.mpr small
  have m := p.trans_le a
  have b : (count A)^2 < count U := by
    unfold count
    rw [← Nat.cast_pow,Nat.cast_lt]
    exact hm
  apply lt_of_le_of_ne (pair_bound T hs hr small)
  intro eq
  have active : count A*(count U-1) ≤ count I*(count U-count A) := by
    by_contra bad
    have z := lt_of_not_ge bad
    have h := mul_le_mul_of_nonneg_right z.le (sub_nonneg.mpr a)
    have w : count I * (count U - count A)^2 / (count A * (count U - 1))
        - (count U - count A) ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ (mul_pos r (sub_pos.mpr m))]
      linarith only [h]
    rw [max_eq_left w,zero_div] at eq
    exact (ne_of_lt ((sub_pos.mpr b).trans_le (pigeonhole T s))) eq
  obtain ⟨bal,reg,uns⟩ := (equality_iff T s r m a (alphabet_budget T) active).mp eq.symm
  have k : count A < count U / count A := (lt_div_iff₀ r).mpr (by rwa [← sq])
  have sep := separated_of_large T bal uns k.le
  have same (i j : I) : partition T i = partition T j := by
    by_contra diff
    have h := Fintype.card_le_of_injective _ (sep i j diff)
    rw [Fintype.card_prod,← sq] at h
    exact not_le_of_gt hm h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have h := class_size T m (p.trans k) bal reg sep i
  have e : block (partition T) i = univ := by
    ext j
    rw [mem_block,same j i]
    simp
  rw [show mass (partition T) i = count I by unfold mass; rw [e,card_univ]; rfl] at h
  have strict := mul_lt_mul_of_pos_left
    (sub_lt_sub_right (div_lt_self (zero_lt_one.trans m) p) 1) (zero_lt_one.trans s)
  exact (ne_of_gt ((div_lt_iff₀ (sub_pos.mpr m)).mpr strict)) h

end PairDefect
