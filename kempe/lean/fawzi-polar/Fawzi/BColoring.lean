import Fawzi.BCells
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Basic

/-! The longest-chain rank partitions every standard support into q antichains. -/

namespace Fawzi.B
variable {m q : ℕ} {s : Finset (Cell m)}

theorem Standard.chain_le (hs : Standard q s) {n : ℕ} (f : Fin n → s)
    (hr : StrictMono (fun i => (f i).val.val.1))
    (hc : StrictMono (fun i => (f i).val.val.2)) : n ≤ q := by
  by_contra! h
  have le : q + 1 ≤ n := h
  exact hs ⟨fun i => (f (i.castLE le)).val, fun i => (f (i.castLE le)).property,
    hr.comp (Fin.strictMono_castLE le), hc.comp (Fin.strictMono_castLE le)⟩

private def ChainBelow (p : s) (n : ℕ) : Prop :=
  ∃ f : Fin n → s, StrictMono (fun i => (f i).val.val.1) ∧
    StrictMono (fun i => (f i).val.val.2) ∧
    ∀ i, (f i).val.val.1 < p.val.val.1 ∧ (f i).val.val.2 < p.val.val.2

private theorem extend_chain {n : ℕ} {p : s} (h : ChainBelow p n) :
    ∃ f : Fin (n+1) → s, StrictMono (fun i => (f i).val.val.1) ∧
      StrictMono (fun i => (f i).val.val.2) ∧
      ∀ i, (f i).val.val.1 ≤ p.val.val.1 ∧ (f i).val.val.2 ≤ p.val.val.2 := by
  obtain ⟨f, hr, hc, hlt⟩ := h
  let g (i : Fin (n+1)) : s := if hi : i.val < n then f ⟨i.val,hi⟩ else p
  have hm (i j : Fin (n+1)) (hij : i < j) :
      (g i).val.val.1 < (g j).val.val.1 ∧ (g i).val.val.2 < (g j).val.val.2 := by
    have hi : i.val < n := by omega
    unfold g
    rw [dite_eq_left hi]
    split
    · exact ⟨hr (show (⟨i.val,hi⟩ : Fin n) < ⟨j.val, by omega⟩ from hij),
        hc (show (⟨i.val,hi⟩ : Fin n) < ⟨j.val, by omega⟩ from hij)⟩
    · exact hlt _
  refine ⟨g, fun i j h => (hm i j h).1, fun i j h => (hm i j h).2, ?_⟩
  intro i
  unfold g
  split
  · exact ⟨(hlt _).1.le, (hlt _).2.le⟩
  · exact ⟨le_rfl, le_rfl⟩

theorem Standard.rank_coloring (hs : Standard q s) :
    ∃ c : s → Fin q, ∀ p r : s, p.val.val.1 < r.val.val.1 →
      p.val.val.2 < r.val.val.2 → c p < c r := by
  classical
  let height (p : s) := Nat.findGreatest (ChainBelow p) q
  have hex (p : s) : ChainBelow p (height p) :=
    Nat.findGreatest_spec (Nat.zero_le q)
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hb (p : s) : height p < q := by
    obtain ⟨f, hr, hc, _⟩ := extend_chain (hex p)
    exact hs.chain_le f hr hc
  refine ⟨fun p => ⟨height p, hb p⟩, ?_⟩
  intro p r hpr hpc
  obtain ⟨f, hr, hc, hle⟩ := extend_chain (hex p)
  have h : ChainBelow r (height p + 1) := ⟨f, hr, hc,
    fun i => ⟨(hle i).1.trans_lt hpr, (hle i).2.trans_lt hpc⟩⟩
  exact Nat.le_findGreatest (show height p + 1 ≤ q from hb p) h

theorem Standard.coloring (hs : Standard q s) :
    ∃ c : s → Fin q, ∀ p r : s, p.val.val.1 < r.val.val.1 →
      p.val.val.2 < r.val.val.2 → c p ≠ c r := by
  obtain ⟨c, hc⟩ := hs.rank_coloring
  exact ⟨c, fun p r h₁ h₂ => (hc p r h₁ h₂).ne⟩

end Fawzi.B
