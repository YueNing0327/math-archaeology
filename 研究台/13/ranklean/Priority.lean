/-
SPDX-License-Identifier: Apache-2.0
Uniform random priorities. A winning label is uniform on its list, while its
rank has the exact minimum-of-a-subset law.
-/
import FiniteLaw
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Basic

open Finset Equiv
noncomputable section
namespace RankRead
open Law

section Symmetry
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [DecidableEq B]

/-- Fibres related by a bijection have equal mass under the uniform law. -/
theorem equal_fibres (g : A → B) (x y : B) (e : Perm A)
    (h : ∀ a, g a = x ↔ g (e a) = y) :
    ((flat A).push g).mass x = ((flat A).push g).mass y := by
  change (flat A).E (fun a => if g a = x then 1 else 0) = (flat A).E (fun a =>
    if g a = y then 1 else 0)
  rw [← E_perm e (fun a => if g a = y then 1 else 0)]
  exact E_congr _ fun a => if_congr (h a) rfl rfl

theorem flat_image (g : A → B) (S : Finset B) (hin : ∀ a, g a ∈ S)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∃ e : Perm A, ∀ a, g a = x ↔ g (e a) = y)
    (x : B) : ((flat A).push g).mass x = if x ∈ S then 1 / (S.card : ℝ) else 0 := by
  let p := (flat A).push g
  have hout (y) (hy : y ∉ S) : p.mass y = 0 := by
    have h : ∀ a, g a ≠ y := fun a he => hy (he ▸ hin a)
    change (flat A).E (fun a => if g a = y then 1 else 0) = 0
    simp only [h, ite_false, E_const]
  split
  next hx =>
    have hsum : (S.card : ℝ) * p.mass x = 1 := by
      calc
        _ = ∑ _ ∈ S, p.mass x := by rw [sum_const, nsmul_eq_mul]
        _ = ∑ y ∈ S, p.mass y := by
          refine sum_congr rfl fun y hy => ?_
          obtain ⟨e, he⟩ := htrans x hx y hy
          exact equal_fibres g x y e he
        _ = ∑ y, p.mass y := sum_subset (subset_univ _) (fun y _ hy => hout y hy)
        _ = _ := p.total
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    exact (eq_div_iff hpos.ne').2 ((mul_comm _ _).trans hsum)
  next hx => exact hout x hx

/-- Any two equally sized subsets are in the same orbit. -/
theorem transport {S T : Finset B} (h : S.card = T.card) :
    ∃ e : Perm B, S.map e.toEmbedding = T := by
  let f := Finset.equivOfCardEq h
  have hc : Fintype.card {x : B // x ∉ S} = Fintype.card {x : B // x ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr f]
  let e := Equiv.subtypeCongr (p := fun x => x ∈ S) (q := fun x => x ∈ T)
    f (Fintype.equivOfCardEq hc)
  refine ⟨e, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  change e x ∈ T
  simp only [e, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
  exact (f ⟨x,hx⟩).property

omit [Fintype B] [DecidableEq B] in
theorem map_mul (S : Finset B) (e p : Perm B) :
    S.map (e * p).toEmbedding = (S.map p.toEmbedding).map e.toEmbedding := by
  rw [map_map]
  rfl

theorem subset_mass (S T : Finset B) :
    ((flat (Perm B)).push (fun p => S.map p.toEmbedding)).mass T =
    if T ∈ powersetCard S.card (univ : Finset B)
      then 1 / ((powersetCard S.card (univ : Finset B)).card : ℝ) else 0 := by
  refine flat_image (fun p : Perm B => S.map p.toEmbedding) (powersetCard S.card univ)
    (fun p => mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩) ?_ T
  intro V hV W hW
  obtain ⟨e, he⟩ := transport ((mem_powersetCard.mp hV).2.trans (mem_powersetCard.mp hW).2.symm)
  refine ⟨Equiv.mulLeft e, fun p => ?_⟩
  change S.map p.toEmbedding = V ↔ S.map (e * p).toEmbedding = W
  rw [map_mul, ← he, (Finset.map_injective e.toEmbedding).eq_iff]

theorem fair_label (x : B) [Nonempty B] :
    (flat (Perm B)).push (fun p => p x) = flat B := by
  refine flat_of_equal fun y z => equal_fibres _ y z (Equiv.mulLeft (Equiv.swap y z)) ?_
  intro p
  change p x = y ↔ Equiv.swap y z (p x) = z
  rw [← (Equiv.swap y z).injective.eq_iff (a := p x) (b := y), Equiv.swap_apply_left]

end Symmetry

section Priority
variable {n : ℕ} {S : Finset (Fin n)}

/-- Return the label of minimum rank in a nonempty list. -/
def first (S : Finset (Fin n)) (hS : S.Nonempty) (p : Perm (Fin n)) : Fin n :=
  (S.exists_min_image p hS).choose

theorem first_mem (hS : S.Nonempty) (p : Perm (Fin n)) : first S hS p ∈ S :=
  (S.exists_min_image p hS).choose_spec.1

theorem first_le (hS : S.Nonempty) (p : Perm (Fin n)) {x : Fin n} (hx : x ∈ S) :
    p (first S hS p) ≤ p x := (S.exists_min_image p hS).choose_spec.2 x hx

theorem first_eq_iff (hS : S.Nonempty) (p : Perm (Fin n)) {x : Fin n} (hx : x ∈ S) :
    first S hS p = x ↔ ∀ z ∈ S, p x ≤ p z := by
  constructor
  · intro he z hz
    rw [← he]
    exact first_le hS p hz
  · intro h
    exact p.injective (le_antisymm (first_le hS p hx) (h _ (first_mem hS p)))

theorem first_mass (hS : S.Nonempty) (x : Fin n) :
    ((flat (Perm (Fin n))).push (first S hS)).mass x =
      if x ∈ S then 1 / (S.card : ℝ) else 0 := by
  refine flat_image _ _ (first_mem hS) ?_ x
  intro a ha b hb
  let e := Equiv.swap a b
  have hin (z) (hz : z ∈ S) : e z ∈ S := by
    by_cases h : z = a
    · simpa [e, h] using hb
    by_cases h' : z = b
    · simpa [e, h'] using ha
    simpa [e, Equiv.swap_apply_of_ne_of_ne h h'] using hz
  refine ⟨Equiv.mulRight e, fun p => ?_⟩
  change first S hS p = a ↔ first S hS (p * e) = b
  rw [first_eq_iff hS p ha, first_eq_iff hS _ hb]
  simp only [Equiv.Perm.mul_apply, show e b = a from Equiv.swap_apply_right a b]
  constructor
  · exact fun h z hz => h _ (hin z hz)
  · intro h z hz
    simpa [e] using h _ (hin z hz)

/-- The predicate that a rank set starts at j, expressed without choosing a minimum. -/
def front (j : Fin n) (T : Finset (Fin n)) : Prop := j ∈ T ∧ T ⊆ Ici j

instance (j : Fin n) (T : Finset (Fin n)) : Decidable (front j T) := by
  unfold front
  infer_instance

theorem first_rank_iff (hS : S.Nonempty) (p : Perm (Fin n)) (j : Fin n) :
    p (first S hS p) = j ↔ front j (S.map p.toEmbedding) := by
  constructor
  · rintro rfl
    refine ⟨mem_map.mpr ⟨_, first_mem hS p, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    exact mem_Ici.mpr (first_le hS p hx)
  · rintro ⟨hj, hlow⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
    exact le_antisymm (first_le hS p hx) (mem_Ici.mp
      (hlow (mem_map.mpr ⟨_, first_mem hS p, rfl⟩)))

/-- Removing the minimum leaves k elements from the positions strictly after j. -/
theorem card_front (k : ℕ) (j : Fin n) :
    ((powersetCard (k + 1) univ).filter (front j)).card = (n - 1 - j.val).choose k := by
  have hnone {V : Finset (Fin n)} (hV : V ∈ powersetCard k (Ioi j)) : j ∉ V :=
    fun hj => (lt_irrefl j) (mem_Ioi.mp ((mem_powersetCard.mp hV).1 hj))
  rw [← Fin.card_Ioi j, ← card_powersetCard]
  refine card_bij' (fun T _ => T.erase j) (fun V _ => insert j V) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hcard, hj, hlow⟩ := mem_filter.mp hT
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hne, hin⟩ := mem_erase.mp hx
      exact mem_Ioi.mpr (lt_of_le_of_ne (mem_Ici.mp (hlow hin)) (Ne.symm hne))
    · rw [card_erase_of_mem hj, (mem_powersetCard.mp hcard).2, Nat.add_sub_cancel]
  · intro V hV
    obtain ⟨hv, hcard⟩ := mem_powersetCard.mp hV
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem (hnone hV), hcard]
    · intro x hx
      rcases mem_insert.mp hx with rfl|hin
      · exact mem_Ici.mpr le_rfl
      · exact mem_Ici.mpr (mem_Ioi.mp (hv hin)).le
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2.1
  · intro V hV
    exact erase_insert (hnone hV)

/-- Zero-based coordinates: layer k has k+1 members and position j denotes j+1. -/
def B (k j : Fin n) : ℝ :=
  ((n - 1 - j.val).choose k.val : ℝ) / (n.choose (k.val + 1) : ℝ)

theorem rank_mass (hS : S.Nonempty) {k : Fin n} (hk : S.card = k.val + 1) (j : Fin n) :
    ((flat (Perm (Fin n))).push (fun p => p (first S hS p))).mass j = B k j := by
  let A := powersetCard S.card (univ : Finset (Fin n))
  let read := fun T => if front j T then (1 : ℝ) else 0
  let places := fun p : Perm (Fin n) => S.map p.toEmbedding
  calc
    _ = ((flat (Perm (Fin n))).push places).E read := by
      rw [E_push]
      change (flat (Perm (Fin n))).E (fun p => if p (first S hS p) = j then 1 else 0) = _
      exact E_congr _ fun p => if_congr (first_rank_iff hS p j) rfl rfl
    _ = ∑ T ∈ A, read T / (A.card : ℝ) := by
      unfold E
      simp only [places, subset_mass, ite_mul, zero_mul, ← sum_filter]
      have hu : univ.filter (fun T => T ∈ A) = A := by ext; simp
      change (∑ T ∈ univ.filter (fun T => T ∈ A), 1 / (A.card : ℝ) * read T) = _
      rw [hu]
      exact sum_congr rfl fun T _ => by rw [div_mul_eq_mul_div, one_mul]
    _ = _ := by
      simp only [B, div_eq_mul_inv, ← sum_mul, read, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, A, hk, card_front,
        card_powersetCard, card_univ, Fintype.card_fin]

end Priority
end RankRead
