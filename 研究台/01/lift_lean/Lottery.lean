/-
SPDX-License-Identifier: Apache-2.0
All finite public ticket budgets, with and without equal weights.
Developed with OpenAI Codex.
-/
import SharpGame

open Finset PI8AProofPI8Reduction
open scoped Classical
namespace DeskLift.Lottery
noncomputable section

/-- Distribution of m equal tickets over twenty slots. -/
def mult (m : ℕ) (i : Fin 20) : ℕ := m / 20 + if i.val < m % 20 then 1 else 0

def ceil20 (m : ℕ) : ℕ := (m + 19) / 20

theorem mult_sum (m : ℕ) : (∑ i, mult m i) = m := by
  have cnt : ∀ r : Fin 20, (univ.filter (fun i : Fin 20 => i.val < r.val)).card = r.val := by
    decide +kernel
  have k : (univ.filter (fun i : Fin 20 => i.val < m%20)).card = m%20 :=
    cnt ⟨m%20, Nat.mod_lt _ (by decide)⟩
  unfold mult
  rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,k,mul_one]
  omega

theorem mult_le (m : ℕ) (i : Fin 20) : mult m i ≤ ceil20 m := by
  unfold mult ceil20
  split <;> omega

variable {X I : Type} [Fintype I] {H : Set (F X)}

/-- We do not need to know which sample a particular ticket misses. -/
theorem one_miss {T : Fin 20 → Decoder X} (g : Guarantee H T (fun _ => 1) 19)
    (s : Y X) (hs : realS H s) :
    (univ.filter (fun i => ¬ Hit (T i) s)).card ≤ 1 := by
  have hit := g s hs
  rw [← sum_filter] at hit
  simp only [sum_const, nsmul_eq_mul, mul_one] at hit
  have n : 19 ≤ (univ.filter (fun i => Hit (T i) s)).card := by exact_mod_cast hit
  have eq := card_filter_add_card_filter_not (s:=univ) (fun i => Hit (T i) s)
  rw [card_univ,Fintype.card_fin] at eq
  omega

theorem reweight {T : Fin 20 → Decoder X} (g : Guarantee H T (fun _ => 1) 19)
    (e : I ↪ Fin 20) (w : I → ℝ) {c : ℝ} (nc : 0 ≤ c) (cap : ∀ i, w i ≤ c) :
    Guarantee H (T ∘ e) w ((∑ i, w i) - c) := by
  intro s hs
  let lost := univ.filter fun i => ¬ Hit (T (e i)) s
  have sub : lost.map e ⊆ univ.filter (fun i => ¬ Hit (T i) s) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have size : lost.card ≤ 1 := by
    rw [← card_map e]
    exact (card_le_card sub).trans (one_miss g s hs)
  have cost : (∑ i ∈ lost, w i) ≤ c := by
    refine (sum_le_sum (fun i (_ : i ∈ lost) => cap i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (lost.card : ℝ) ≤ 1 by exact_mod_cast size) nc).trans_eq
      (one_mul _)
  simp only [Function.comp_apply]
  rw [← sum_filter]
  have eq := sum_filter_add_sum_filter_not (univ : Finset I) (fun i => Hit (T (e i)) s) w
  exact sub_le_iff_le_add.mpr (eq.symm.le.trans (add_le_add le_rfl cost))

theorem fails (t : ℕ) (d : Decoder (shared t).X) :
    ∃ s, realS (shared t).H s ∧ ¬ Hit d s := by
  by_contra! h
  have win : Wins (shared t).H (cap 1) d := fun s hs => h s hs
  have no := (shared_good t).2.2.2.1
  exact no (comp_of_wins win (fun _ hm => hm))

/-- Every individual ticket has a failing sample. Its weight is a lower
bound on the worst failure probability of the mixture. -/
theorem ticket_cap {t : ℕ} {w : I → ℝ} {T : I → Decoder (shared t).X} {q : ℝ}
    (nw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (g : Guarantee (shared t).H T w q)
    (i : I) : w i ≤ 1 - q := by
  obtain ⟨s,hs,loss⟩ := fails t (T i)
  have hit := g s hs
  rw [← sum_filter] at hit
  have budget : w i + ∑ j ∈ univ.filter (fun j => Hit (T j) s), w j ≤ 1 := by
    rw [← sum_insert (by simp [loss] : i ∉ univ.filter (fun j => Hit (T j) s)),← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nw j)
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hit).trans budget)

/-- A multiset of m equiprobable tickets is given by the multiplicities of
its tables. The score is counted in tickets and therefore integral. -/
def Equal (t m k : ℕ) : Prop :=
  ∃ (n : ℕ) (weights : Fin n → ℕ) (T : Fin n → Decoder (shared t).X),
    (∑ i, weights i) = m ∧ Guarantee (shared t).H T (fun i => (weights i : ℝ)) k

theorem equal_curve (t m : ℕ) :
    IsGreatest {k : ℕ | Equal t m k} (m - ceil20 m) := by
  constructor
  · obtain ⟨T,g⟩ := Twenty.all_lower t
    refine ⟨20,mult m,T,mult_sum m,?_⟩
    have h := reweight g (Function.Embedding.refl _) (fun i => (mult m i : ℝ))
      (c:=(ceil20 m : ℝ)) (by positivity) (by intro i; exact_mod_cast mult_le m i)
    have le : ceil20 m ≤ m := by unfold ceil20; omega
    rw [← Nat.cast_sum,mult_sum,← Nat.cast_sub le] at h
    exact h
  · rintro k ⟨n,w,T,total,g⟩
    have h := Cert.all_upper t (fun i => Nat.cast_nonneg (w i)) g
    rw [← Nat.cast_sum,total] at h
    have z : 20 * k ≤ 19 * m := by exact_mod_cast h
    unfold ceil20
    omega

/-- At most m public outcomes with arbitrary probabilities. -/
def Budget (t m : ℕ) (q : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (T : Fin n → Decoder (shared t).X),
    n ≤ m ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ Guarantee (shared t).H T w q

theorem real_curve (t m : ℕ) (pos : 0 < m) :
    IsGreatest {q : ℝ | Budget t m q} (1 - 1 / (min m 20 : ℕ)) := by
  let s := min m 20
  have hs : 0 < s := lt_min pos (by decide)
  have ps : (0:ℝ) < s := by exact_mod_cast hs
  have le : s ≤ 20 := min_le_right _ _
  constructor
  · obtain ⟨T,g⟩ := Twenty.all_lower t
    let e : Fin s ↪ Fin 20 := ⟨Fin.castLE le, fun _ _ h => Fin.ext (congrArg (@Fin.val 20) h)⟩
    let w : Fin s → ℝ := fun _ => 1/s
    have total : ∑ i, w i = 1 := by
      simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    refine ⟨s,w,T ∘ e,min_le_left _ _,fun _ => by unfold w; positivity,total,?_⟩
    have z := reweight g e w (c:=1/s) (by positivity) (fun _ => le_rfl)
    rw [total] at z
    exact z
  · rintro q ⟨n,w,T,lim,nw,total,g⟩
    have u := Cert.all_upper t nw g
    rw [total] at u
    by_cases hm : m ≤ 20
    · rw [min_eq_left hm]
      have y : 1 ≤ (m:ℝ) * (1-q) := by
        have b := sum_le_sum (s:=univ) (fun i _ => ticket_cap nw total g i)
        rw [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
        exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lim) (by linarith))
      have c : 1 / (m:ℝ) ≤ 1-q := by
        rw [div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < m),mul_comm]
        exact y
      linarith
    · rw [min_eq_right (by omega : 20 ≤ m)]
      norm_num
      linarith

/-- At the smallest optimal support, the weights and the failure pattern
are forced: every weight is 1/20 and two tickets cannot fail the same row. -/
theorem rigid {t : ℕ} {w : Fin 20 → ℝ} {T : Fin 20 → Decoder (shared t).X}
    (nw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (g : Guarantee (shared t).H T w (19/20)) :
    (∀ i, w i = 1/20) ∧ Function.Injective T ∧
      ∀ s, realS (shared t).H s → (univ.filter (fun i => ¬ Hit (T i) s)).card ≤ 1 := by
  have bound (i : Fin 20) (_ : i ∈ univ) : w i ≤ 1/20 := by
    linarith only [ticket_cap nw total g i]
  have sum : ∑ i, w i = ∑ _i : Fin 20, (1:ℝ)/20 := by rw [total]; norm_num
  have fixed (i : Fin 20) : w i = 1/20 :=
    (sum_eq_sum_iff_of_le bound).mp sum i (mem_univ _)
  have scaled : Guarantee (shared t).H T (fun _ => 1) 19 := by
    intro s hs
    have h := g s hs
    have eq : (∑ i, if Hit (T i) s then (1:ℝ) else 0) =
        20 * ∑ i, if Hit (T i) s then w i else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [fixed]
      split <;> norm_num
    linarith only [h,eq]
  refine ⟨fixed,?_,one_miss scaled⟩
  intro i j eq
  obtain ⟨s,hs,miss⟩ := fails t (T i)
  have h := card_le_one.mp (one_miss scaled s hs)
  exact h i (mem_filter.mpr ⟨mem_univ _,miss⟩) j (mem_filter.mpr ⟨mem_univ _,eq ▸ miss⟩)

#print axioms equal_curve
#print axioms real_curve
#print axioms rigid
end
end DeskLift.Lottery
