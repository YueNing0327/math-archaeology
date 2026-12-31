/-
SPDX-License-Identifier: Apache-2.0
Sorted rows, optimal list guesses and the actual uniform-layer sampler.
-/
import Priority
import PrefixLayers
import Mathlib.Data.Fin.Tuple.Sort

open Finset Equiv
noncomputable section
namespace RankRead
open Law
variable {n : ℕ}

/-- The first k+1 labels in order e (from positions to labels). -/
def block (e : Perm (Fin n)) (k : Fin n) := (Iic k).map e.toEmbedding

theorem block_card (e : Perm (Fin n)) (k : Fin n) :
    (block e k).card = k.val + 1 := by rw [block, card_map, Fin.card_Iic]

theorem block_ne (e : Perm (Fin n)) (k : Fin n) :
    (block e k).Nonempty := card_pos.mp (by rw [block_card]; exact Nat.succ_pos _)

theorem block_mem (e : Perm (Fin n)) (k i : Fin n) : e i ∈ block e k ↔ i ≤ k := by
  rw [block, mem_map_equiv, Equiv.symm_apply_apply, mem_Iic]

def chooseFirst (e : Perm (Fin n)) (k : Fin n) := first (block e k) (block_ne e k)

def uniformList (e : Perm (Fin n)) (k : Fin n) : Law (Fin n) :=
  (flat (Perm (Fin n))).push (chooseFirst e k)

theorem uniformList_mass (e : Perm (Fin n)) (k x : Fin n) :
    (uniformList e k).mass x = if x ∈ block e k then 1 / (k.val + 1 : ℝ) else 0 := by
  rw [uniformList, chooseFirst, first_mass, block_card, Nat.cast_add, Nat.cast_one]

theorem uniformList_at (e : Perm (Fin n)) (k i : Fin n) :
    (uniformList e k).mass (e i) = PrefixLayers.uniform k.val i.val := by
  simp only [uniformList_mass, block_mem, Fin.le_def, PrefixLayers.uniform, Nat.lt_succ_iff]

namespace Law
variable (p : Law (Fin n))

def order := Tuple.sortDesc p.mass

def ranked (i : ℕ) := if h : i < n then p.mass (p.order ⟨i,h⟩) else 0

theorem ranked_at (i : Fin n) : p.ranked i.val = p.mass (p.order i) := by
  rw [ranked, dite_eq_left i.isLt]

theorem ranked_end (i : ℕ) (hi : n ≤ i) : p.ranked i = 0 := by
  rw [ranked, dite_eq_right (not_lt.mpr hi)]

theorem ranked_dec (i : ℕ) (hi : i < n) : p.ranked (i + 1) ≤ p.ranked i := by
  by_cases h : i + 1 < n
  · rw [ranked, ranked, dite_eq_left h, dite_eq_left hi]
    exact Tuple.antitone_sortDesc p.mass (show (⟨i,hi⟩ : Fin n) ≤ ⟨i+1,h⟩ from
      Fin.mk_le_mk.mpr (Nat.le_succ _))
  · rw [ranked_end p _ (not_lt.mp h), ranked, dite_eq_left hi]
    exact p.nonneg _

theorem ranked_total : ∑ i ∈ range n, p.ranked i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [ranked_at, Equiv.sum_comp p.order p.mass, p.total]

def layer : Law (Fin n) where
  mass k := PrefixLayers.weight p.ranked k.val
  nonneg k := (PrefixLayers.weights_probability (p.ranked_end n le_rfl)
    p.ranked_dec p.ranked_total).1 k.val (mem_range.mpr k.isLt)
  total := (Fin.sum_univ_eq_sum_range (PrefixLayers.weight p.ranked) n).trans
    (PrefixLayers.weights_probability (p.ranked_end n le_rfl) p.ranked_dec p.ranked_total).2

/-- Randomizing the layer and using a fresh uniform priority reproduces the exact row. -/
theorem reproduce : p.layer.mix (uniformList p.order) = p := by
  ext x
  obtain ⟨i, rfl⟩ := p.order.surjective x
  change (∑ k : Fin n, PrefixLayers.weight p.ranked k.val *
    (uniformList p.order k).mass (p.order i)) = _
  simp only [uniformList_at]
  rw [Fin.sum_univ_eq_sum_range (fun k => PrefixLayers.weight p.ranked k *
    PrefixLayers.uniform k i.val) n, ← PrefixLayers.recompose (p.ranked_end n le_rfl) i.isLt.le,
    ranked_at]

/-- Include the zero padding so that the last discrete second difference is literal. -/
def top (j : ℕ) := ∑ i ∈ range j, p.ranked i

theorem top_clip (j : ℕ) : p.top j = ∑ i ∈ range (min j n), p.ranked i := by
  refine (sum_subset (range_subset_range.mpr (min_le_left j n)) ?_).symm
  intro i hi h
  have hij := mem_range.mp hi
  apply p.ranked_end
  exact not_lt.mp (fun hin => h (mem_range.mpr (lt_min hij hin)))

theorem top_rep (j : ℕ) : p.top j =
    p.layer.E (fun k => min ((j : ℝ) / (k.val + 1 : ℝ)) 1) := by
  rw [top_clip, PrefixLayers.prefix_mass (p.ranked_end n le_rfl)]
  exact (Fin.sum_univ_eq_sum_range (fun k => PrefixLayers.weight p.ranked k *
    min ((j : ℝ) / (k + 1 : ℝ)) 1) n).symm

theorem layer_bend (k : Fin n) : p.layer.mass k = (k.val + 1 : ℝ) *
    (2 * p.top (k.val + 1) - p.top k.val - p.top (k.val + 2)) := by
  simp only [layer, PrefixLayers.weight, top, sum_range_succ]
  ring

theorem top_optimal (S : Finset (Fin n)) {j : ℕ} (hj : S.card ≤ j) :
    ∑ x ∈ S, p.mass x ≤ p.top j := by
  let e := p.order.symm.toEmbedding.trans Fin.valEmbedding
  have hS : S.map e ⊆ range n := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (p.order.symm x).isLt
  have h := PrefixLayers.prefix_optimal (p.ranked_end n le_rfl) p.ranked_dec hS
    (j := j) (by rw [card_map]; exact hj)
  rw [sum_map] at h
  rw [top_clip]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun x _ => ?_
  change p.mass x = p.ranked (p.order.symm x).val
  rw [ranked_at, Equiv.apply_symm_apply]

theorem top_attained (j : ℕ) :
    ∃ S : Finset (Fin n), S.card ≤ j ∧ ∑ x ∈ S, p.mass x = p.top j := by
  let I := (univ : Finset (Fin n)).filter (fun i => i.val < j)
  have him : I.map Fin.valEmbedding = range (min j n) := by
    ext i
    simp only [I, mem_map, mem_filter, mem_univ, true_and, mem_range, lt_min_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx,x.isLt⟩
    · exact fun h => ⟨⟨i,h.2⟩,h.1,rfl⟩
  refine ⟨I.map p.order.toEmbedding, ?_, ?_⟩
  · rw [card_map, ← card_map Fin.valEmbedding, him, card_range]
    exact min_le_left _ _
  · rw [top_clip, ← him, sum_map, sum_map]
    exact sum_congr rfl fun i _ => (p.ranked_at i).symm

end Law

theorem top_uniform (e : Perm (Fin n)) (k : Fin n) (j : ℕ) :
    (uniformList e k).top j = min ((j : ℝ) / (k.val + 1 : ℝ)) 1 := by
  let p := uniformList e k
  have h : Antitone (p.mass ∘ e) := by
    intro i l hil
    simp only [Function.comp_apply, p, uniformList_mass, block_mem]
    by_cases hl : l ≤ k
    · rw [ite_eq_left hl, ite_eq_left (hil.trans hl)]
    · rw [ite_eq_right hl]
      split <;> positivity
  have he : p.mass ∘ p.order = p.mass ∘ e :=
    Tuple.unique_antitone (Tuple.antitone_sortDesc p.mass) h
  rw [Law.top_clip, ← PrefixLayers.uniform_prefix k.isLt j]
  refine sum_congr rfl fun i hi => ?_
  have hin := (lt_min_iff.mp (mem_range.mp hi)).2
  let x : Fin n := ⟨i,hin⟩
  exact (p.ranked_at x).trans ((congrFun he x).trans (uniformList_at e k x))

end RankRead
