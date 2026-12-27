import Fawzi.BPathBound

/-! The converse: assigning each cell its within-layer index gives an antichain
coloring. This proves an actual bijection, not just a bound on the number of
top-dimensional standard supports. -/

namespace Fawzi.B

open Finset

variable {m q : ℕ} {s : Finset (Cell m)} {u : ℕ → Finset ℕ}

def supportOfLayers (m : ℕ) (u : ℕ → Finset ℕ) : Finset (Cell m) :=
  univ.filter fun p => p.val.1.val ∈ u (p.val.2.val - p.val.1.val)

theorem mem_supportOfLayers (p : Cell m) :
    p ∈ supportOfLayers m u ↔ p.val.1.val ∈ u (p.val.2.val - p.val.1.val) := by
  simp only [supportOfLayers, mem_filter, mem_univ, true_and]

theorem supportOfLayers_layerRows (s : Finset (Cell m)) :
    supportOfLayers m (layerRows s) = s := by
  ext p
  rw [mem_supportOfLayers, mem_layerRows]
  have hle := p.property
  constructor
  · rintro ⟨r, hi, hj⟩
    have he : r.val = p := Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext (by omega)))
    exact he ▸ r.property
  · exact fun hp => ⟨⟨p,hp⟩, rfl, by dsimp; omega⟩

theorem layerRows_supportOfLayers (h : ∀ d, u d ⊆ range (m-d)) :
    layerRows (supportOfLayers m u) = u := by
  funext d
  ext i
  rw [mem_layerRows]
  constructor
  · rintro ⟨p, hi, hj⟩
    have hp := (mem_supportOfLayers p.val).mp p.property
    rwa [hi, hj, Nat.add_sub_cancel_left] at hp
  · intro hi
    have hb := mem_range.mp (h d hi)
    let p : Cell m := ⟨(⟨i, by omega⟩, ⟨i+d, by omega⟩), by exact Nat.le_add_right i d⟩
    have hp : p ∈ supportOfLayers m u := by
      rw [mem_supportOfLayers]
      change i ∈ u (i+d-i)
      rwa [Nat.add_sub_cancel_left]
    exact ⟨⟨p,hp⟩, rfl, rfl⟩

/-- At fixed rank, rows decrease weakly and columns increase weakly with the layer. -/
theorem PathRows.compare (h : PathRows q m u) {d e : ℕ} (hle : d ≤ e)
    (i : ℕ) (he : i < (u e).card) (hd : i < (u d).card) :
    let a := (u d).orderEmbOfFin rfl ⟨i,hd⟩
    let b := (u e).orderEmbOfFin rfl ⟨i,he⟩
    b ≤ a ∧ a + d ≤ b + e := by
  induction hle with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step e hde ih =>
    simp only [Nat.succ_eq_add_one] at he ⊢
    have hmid : i < (u e).card := by
      have h₀ := h.2.1 e
      have h₁ := h.2.1 (e+1)
      omega
    have hp := ih hmid
    have hstep := h.2.2 e i he hmid
    dsimp only at hp hstep ⊢
    omega

private theorem path_row_index (h : PathRows q m u) {d j : ℕ} (hj : j ∈ u d) :
    ∃ i : Fin q, ∃ hi : i.val < (u d).card, (u d).orderEmbOfFin rfl ⟨i.val, hi⟩ = j := by
  let y : u d := ⟨j, hj⟩
  let k := ((u d).orderIsoOfFin rfl).symm y
  have hk : k.val < q := k.isLt.trans_le ((h.2.1 d).le.trans (min_le_left _ _))
  refine ⟨⟨k.val,hk⟩, k.isLt, ?_⟩
  exact congrArg Subtype.val (((u d).orderIsoOfFin rfl).apply_symm_apply y)

theorem PathRows.standard (h : PathRows q m (layerRows s)) : Standard q s := by
  rintro ⟨f, hf, hr, hc⟩
  let d (k : Fin (q+1)) := (f k).val.2.val - (f k).val.1.val
  have hrow (k : Fin (q+1)) : (f k).val.1.val ∈ layerRows s (d k) :=
    mem_layerRows.mpr ⟨⟨f k, hf k⟩, rfl, by
      have hle := (f k).property
      dsimp [d]
      omega⟩
  let c (k : Fin (q+1)) := (path_row_index h (hrow k)).choose
  have hs (k : Fin (q+1)) : ∃ hi : (c k).val < (layerRows s (d k)).card,
      (layerRows s (d k)).orderEmbOfFin rfl ⟨(c k).val,hi⟩ = (f k).val.1.val :=
    (path_row_index h (hrow k)).choose_spec
  have he (k l : Fin (q+1)) (hlt : k < l) : c k ≠ c l := by
    intro hkl
    have hl := hs l
    rw [← hkl] at hl
    obtain ⟨hk, hk'⟩ := hs k
    obtain ⟨hl, hl'⟩ := hl
    have hr' : (f k).val.1 < (f l).val.1 := hr hlt
    have hc' : (f k).val.2 < (f l).val.2 := hc hlt
    rcases le_total (d k) (d l) with hd | hd
    · have hp := h.compare hd (c k).val hl hk
      dsimp only at hp
      omega
    · have hp := h.compare hd (c k).val hk hl
      have hk₂ := (f k).property
      have hl₂ := (f l).property
      dsimp only at hp
      rw [hk', hl'] at hp
      unfold d at hp
      omega
  have hi : Function.Injective c := by
    intro k l hkl
    exact (lt_trichotomy k l).elim (fun hlt => (he k l hlt hkl).elim)
      (fun h' => h'.elim id (fun hlt => (he l k hlt hkl.symm).elim))
  have hle := Fintype.card_le_of_injective c hi
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

theorem PathRows.card_eq (h : PathRows q m (layerRows s)) :
    s.card = m*(m+1)/2 - (m-q)*(m-q+1)/2 := by
  rw [card_eq_sum_layerRows, ← sum_min_layer]
  exact sum_congr rfl fun d _ => h.2.1 d

theorem maximal_iff_pathRows :
    (Standard q s ∧ s.card = m*(m+1)/2 - (m-q)*(m-q+1)/2) ↔
      PathRows q m (layerRows s) :=
  ⟨fun hs => hs.1.pathRows hs.2, fun h => ⟨h.standard, h.card_eq⟩⟩

def maximalEquivPathRows (q r : ℕ) :
    {s : Finset (Cell (q+r)) // Standard q s ∧ s.card = (q+r)*(q+r+1)/2-r*(r+1)/2} ≃
    {u : ℕ → Finset ℕ // PathRows q (q+r) u} where
  toFun s := ⟨layerRows s.val, maximal_iff_pathRows.mp (by
    rw [Nat.add_sub_cancel_left]
    exact s.property)⟩
  invFun u := ⟨supportOfLayers (q+r) u.val, by
    have hp : PathRows q (q+r) (layerRows (supportOfLayers (q+r) u.val)) := by
      rw [layerRows_supportOfLayers u.property.1]
      exact u.property
    simpa only [Nat.add_sub_cancel_left] using maximal_iff_pathRows.mpr hp⟩
  left_inv s := Subtype.ext (supportOfLayers_layerRows s.val)
  right_inv u := Subtype.ext (layerRows_supportOfLayers u.property.1)

end Fawzi.B

