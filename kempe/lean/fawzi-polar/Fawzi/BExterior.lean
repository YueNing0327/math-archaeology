import Fawzi.BMoment

/-! # B: counting the exterior positions on each antidiagonal -/

namespace Fawzi.B

/-- Upper triangular positions for which at least one index is outside the centre. -/
def outsideLine (m h s : ℕ) : Finset (Fin m × Fin m) :=
  (upperLine m s).filter fun p => ¬(h ≤ p.1.val ∧ p.2.val + h < m)

theorem outsideLine_subset (m h s : ℕ) : outsideLine m h s ⊆ upperLine m s :=
  Finset.filter_subset _ _

theorem outsideLine_card (m h s : ℕ) :
    (outsideLine m h s).card = min h (upperLine m s).card := by
  let offset (p : Fin m × Fin m) := p.1.val - (s + 1 - m)
  have hinj : Set.InjOn offset ↑(outsideLine m h s) := by
    intro p hp q hq hpq
    have hp' := (mem_upperLine_iff.mp (outsideLine_subset m h s hp)).1
    have hq' := (mem_upperLine_iff.mp (outsideLine_subset m h s hq)).1
    dsimp [offset] at hpq
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hle : (outsideLine m h s).card ≤ h := by
    conv_rhs => rw [← Finset.card_range h]
    refine Finset.card_le_card_of_injOn offset ?_ hinj
    intro p hp
    obtain ⟨hline, hext⟩ := Finset.mem_filter.mp hp
    have hs := (mem_upperLine_iff.mp hline).1
    apply Finset.mem_range.mpr
    dsimp [offset]
    omega
  refine le_antisymm (le_min hle (Finset.card_le_card (outsideLine_subset m h s))) ?_
  by_cases hall : upperLine m s ⊆ outsideLine m h s
  · exact le_trans (min_le_right _ _) (Finset.card_le_card hall)
  obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp hall
  obtain ⟨hs, hij⟩ := mem_upperLine_iff.mp hp
  have hmid : h ≤ p.1.val ∧ p.2.val + h < m := by
    by_contra hc
    exact hp' (Finset.mem_filter.mpr ⟨hp, hc⟩)
  have him : Finset.range h ⊆ (outsideLine m h s).image offset := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let i := s + 1 - m + k
    have hi : i < p.1.val := by dsimp [i]; omega
    let u : Fin m := ⟨i, by omega⟩
    let v : Fin m := ⟨s - i, by dsimp [i]; omega⟩
    refine Finset.mem_image.mpr ⟨(u,v), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_upperLine_iff.mpr ⟨?_, ?_⟩, ?_⟩ <;> simp only [Fin.le_def, u, v, i] <;> omega
    · dsimp [offset, u, i]
      omega
  have hge := (Finset.card_le_card him).trans Finset.card_image_le
  rw [Finset.card_range] at hge
  exact (min_le_left _ _).trans hge

end Fawzi.B

