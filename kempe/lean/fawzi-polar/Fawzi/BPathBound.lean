import Fawzi.BPathDefs
import Fawzi.BColoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Standard supports, their sharp cardinal bound, and saturation on each superdiagonal. -/

namespace Fawzi.B

open Finset

variable {m q : ℕ} {s : Finset (Cell m)}

theorem mem_layerRows {d i : ℕ} :
    i ∈ layerRows s d ↔ ∃ p : s, p.val.val.1.val = i ∧ p.val.val.2.val = i + d := by
  rw [layerRows, mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨hs, hd⟩ := mem_filter.mp hp
    have hle := p.property
    refine ⟨⟨p, hs⟩, he, ?_⟩
    change p.val.2.val = i + d
    omega
  · rintro ⟨p, hi, hj⟩
    exact ⟨p.val, mem_filter.mpr ⟨p.property, by omega⟩, hi⟩

theorem layerRows_subset_range (s : Finset (Cell m)) (d : ℕ) :
    layerRows s d ⊆ range (m - d) := by
  intro i hi
  obtain ⟨p, _, hp⟩ := mem_layerRows.mp hi
  exact mem_range.mpr (by omega)

theorem card_eq_sum_layerRows (s : Finset (Cell m)) :
    s.card = ∑ d ∈ range m, (layerRows s d).card := by
  have h : Set.MapsTo (fun p : Cell m => p.val.2.val - p.val.1.val) ↑s ↑(range m) :=
    fun p _ => mem_range.mpr (show p.val.2.val - p.val.1.val < m by omega)
  refine (card_eq_sum_card_fiberwise h).trans (sum_congr rfl fun d _ => ?_)
  symm
  apply card_image_of_injOn
  intro p hp r hr he
  obtain ⟨_, hp⟩ := mem_filter.mp hp
  obtain ⟨_, hr⟩ := mem_filter.mp hr
  change p.val.1.val = r.val.1.val at he
  have h₁ := p.property
  have h₂ := r.property
  exact Subtype.ext (Prod.ext (Fin.ext he) (Fin.ext (by omega)))

private noncomputable def layerCell (s : Finset (Cell m)) (d : ℕ) {n : ℕ}
    (h : (layerRows s d).card = n) (i : Fin n) : s :=
  (mem_layerRows.mp ((layerRows s d).orderEmbOfFin_mem h i)).choose

private theorem layerCell_spec (s : Finset (Cell m)) (d : ℕ) {n : ℕ}
    (h : (layerRows s d).card = n) (i : Fin n) :
    (layerCell s d h i).val.val.1.val = (layerRows s d).orderEmbOfFin h i ∧
    (layerCell s d h i).val.val.2.val = (layerRows s d).orderEmbOfFin h i + d :=
  (mem_layerRows.mp ((layerRows s d).orderEmbOfFin_mem h i)).choose_spec

private theorem layerCell_lt (s : Finset (Cell m)) (d : ℕ) {n : ℕ}
    (h : (layerRows s d).card = n) {i j : Fin n} (hij : i < j) :
    (layerCell s d h i).val.val.1 < (layerCell s d h j).val.val.1 ∧
    (layerCell s d h i).val.val.2 < (layerCell s d h j).val.val.2 := by
  have hc := ((layerRows s d).orderEmbOfFin h).strictMono hij
  obtain ⟨hi, hi'⟩ := layerCell_spec s d h i
  obtain ⟨hj, hj'⟩ := layerCell_spec s d h j
  omega

theorem Standard.layerRows_card_le (hs : Standard q s) (d : ℕ) :
    (layerRows s d).card ≤ min q (m-d) := by
  refine le_min (hs.chain_le (layerCell s d rfl) ?_ ?_) ?_
  · exact fun i j h => (layerCell_lt s d rfl h).1
  · exact fun i j h => (layerCell_lt s d rfl h).2
  · simpa using card_le_card (layerRows_subset_range s d)

private theorem triangle_step (m : ℕ) :
    (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
  rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
  omega

theorem sum_min_layer (q m : ℕ) :
    ∑ d ∈ range m, min q (m-d) = m*(m+1)/2 - (m-q)*(m-q+1)/2 := by
  have aux (n : ℕ) :
      (∑ d ∈ range n, min q (n-d)) + (n-q)*(n-q+1)/2 = n*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', triangle_step n]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      by_cases hq : q ≤ n
      · rw [show n+1-q = n-q+1 by omega, triangle_step (n-q)]
        omega
      · rw [show n+1-q = 0 by omega]
        rw [show n-q = 0 by omega] at ih
        omega
  exact Nat.eq_sub_of_add_eq (aux m)

theorem Standard.card_le (hs : Standard q s) :
    s.card ≤ m*(m+1)/2 - (m-q)*(m-q+1)/2 := by
  rw [card_eq_sum_layerRows, ← sum_min_layer]
  exact sum_le_sum (fun d _ => hs.layerRows_card_le d)

theorem Standard.layerRows_card_eq (hs : Standard q s)
    (hcard : s.card = m*(m+1)/2 - (m-q)*(m-q+1)/2) (d : ℕ) :
    (layerRows s d).card = min q (m-d) := by
  by_cases hd : d < m
  · rw [card_eq_sum_layerRows, ← sum_min_layer] at hcard
    exact (sum_eq_sum_iff_of_le (fun i _ => hs.layerRows_card_le i)).mp hcard d (mem_range.mpr hd)
  · have h := hs.layerRows_card_le d
    omega


private theorem layer_color_eq (c : s → Fin q)
    (hc : ∀ p r : s, p.val.val.1 < r.val.val.1 → p.val.val.2 < r.val.val.2 → c p < c r)
    (d : ℕ) (h : (layerRows s d).card = q) (i : Fin q) :
    c (layerCell s d h i) = i := by
  have hm : StrictMono (fun j => c (layerCell s d h j)) :=
    fun _ _ hj => hc _ _ (layerCell_lt s d h hj).1 (layerCell_lt s d h hj).2
  exact le_antisymm (hm.dual.le_apply (x := OrderDual.toDual i)) hm.le_apply

private theorem full_layer_rank (u : Finset ℕ) {n : ℕ}
    (h : u ⊆ range n) (he : u.card = n) (i : Fin u.card) :
    u.orderEmbOfFin rfl i = i.val := by
  have hm (j : Fin u.card) : j.val ∈ u := by
    have hfull : u = range n := eq_of_subset_of_card_le h (by rw [he, card_range])
    apply (show range n ⊆ u from hfull.ge)
    apply mem_range.mpr
    exact j.isLt.trans_le he.le
  have hall : (fun j : Fin u.card => j.val) = ⇑(u.orderEmbOfFin rfl) :=
    orderEmbOfFin_unique rfl hm (fun _ _ h => h)
  exact (congrFun hall i).symm

/-- The saturated layers are q disjoint directed paths.  When both layers have
q cells the longest-chain rank agrees with their index, ruling out a jump.
Shorter layers must be full, so every remaining path stays on its row. -/
theorem Standard.pathRows (hs : Standard q s)
    (hcard : s.card = m*(m+1)/2 - (m-q)*(m-q+1)/2) :
    PathRows q m (layerRows s) := by
  have hl := hs.layerRows_card_eq hcard
  refine ⟨layerRows_subset_range s, hl, ?_⟩
  intro d i hi hj
  dsimp only
  by_cases h : q ≤ m-(d+1)
  · obtain ⟨c,hc⟩ := hs.rank_coloring
    have h₀ : (layerRows s d).card = q := (hl d).trans (min_eq_left (by omega))
    have h₁ : (layerRows s (d+1)).card = q := (hl _).trans (min_eq_left h)
    let k : Fin q := ⟨i, by omega⟩
    let p := layerCell s d h₀ k
    let r := layerCell s (d+1) h₁ k
    have hpr : c p = c r := (layer_color_eq c hc d h₀ k).trans (layer_color_eq c hc _ h₁ k).symm
    have hpa : p.val.val.1.val = (layerRows s d).orderEmbOfFin rfl ⟨i,hj⟩ :=
      (layerCell_spec s d h₀ k).1.trans (orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    have hrb : r.val.val.1.val = (layerRows s (d+1)).orderEmbOfFin rfl ⟨i,hi⟩ :=
      (layerCell_spec s _ h₁ k).1.trans (orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl)
    have hpc : p.val.val.2.val = p.val.val.1.val + d := by
      dsimp only [p]
      rw [(layerCell_spec s d h₀ k).1, (layerCell_spec s d h₀ k).2]
    have hrc : r.val.val.2.val = r.val.val.1.val + (d+1) := by
      dsimp only [r]
      rw [(layerCell_spec s _ h₁ k).1, (layerCell_spec s _ h₁ k).2]
    constructor
    · by_contra! hlt
      exact (hc p r (by omega) (by omega)).ne hpr
    · by_contra! hlt
      exact (hc r p (by omega) (by omega)).ne hpr.symm
  · have he (e : ℕ) (he : d ≤ e) : (layerRows s e).card = m-e :=
      (hl e).trans (min_eq_right (by omega))
    rw [full_layer_rank _ (layerRows_subset_range s d) (he d le_rfl),
      full_layer_rank _ (layerRows_subset_range s (d+1)) (he (d+1) (by omega))]
    exact ⟨le_rfl, Nat.le_succ i⟩

end Fawzi.B

