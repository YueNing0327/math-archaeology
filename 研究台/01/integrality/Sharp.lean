/-
SPDX-License-Identifier: Apache-2.0
One missing sample suffices; adding just one new allowed key repairs it.
Developed with OpenAI Codex.
-/
import Fractional

namespace DeskSeparation
open Axis Word Finset PI8AProofPI8Reduction

/-- Distinct samples, not the multiset of pairs (concept, erasure mask). -/
def rows : Finset (Sample Axis) :=
  univ.filter fun s => ∃ v, ∀ z ∈ s, bit v z.1 = z.2

theorem mem_rows (s : Sample Axis) : s ∈ rows ↔ realS H s := by
  simp [rows, realS, fits, H]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem total : rows.card = 69 := by decide +kernel

abbrev Decoder := Sample Axis → Axis → Bool

def hit (k : ℕ) (dec : Decoder) (s : Sample Axis) :=
  ∃ u, u ⊆ s ∧ u.card ≤ k ∧ fits s (dec u)

theorem comp_of_hits {k : ℕ} {dec : Decoder} (good : ∀ s ∈ rows, hit k dec s) :
    Comp H k := by
  classical
  have h : ∀ s, ∃ u, s ∈ rows → u ⊆ s ∧ u.card ≤ k ∧ fits s (dec u) := by
    intro s
    by_cases hs : s ∈ rows
    · obtain ⟨u,h⟩ := good s hs
      exact ⟨u,fun _ => h⟩
    · exact ⟨∅,fun h => False.elim (hs h)⟩
  choose enc he using h
  refine ⟨enc,dec,?_⟩
  rintro s ⟨g,hg,m⟩
  obtain ⟨hs,hk,hf⟩ := he s ((mem_rows s).mpr ⟨g,hg,by rintro ⟨i,b⟩; exact m i b⟩)
  exact ⟨hs,hk,fun i b => hf (i,b)⟩

open scoped Classical in
noncomputable def successes (dec : Decoder) : Finset (Sample Axis) := rows.filter (hit 1 dec)

theorem upper (dec : Decoder) : (successes dec).card ≤ 68 := by
  classical
  have ne : successes dec ≠ rows := by
    intro e
    apply no_comp
    apply comp_of_hits (dec:=dec)
    intro s hs
    have h : s ∈ successes dec := e.symm ▸ hs
    exact (mem_filter.mp h).2
  have sub : successes dec ⊆ rows := filter_subset _ _
  have proper : successes dec ⊂ rows := ⟨sub,fun h => ne (Subset.antisymm sub h)⟩
  have lt := card_lt_card proper
  rw [total] at lt
  omega

def choice : Key Axis → Word
  | none => T
  | some (a,false) => U
  | some (a,true) => V
  | some (b,false) => B
  | some (b,true) => R
  | some (c,false) => A
  | some (c,true) => S
  | some (d,false) => Q
  | some (d,true) => P

def hole : Sample Axis := {(a,false),(b,true),(d,true)}  -- 01?1

def fixKey : Sample Axis := {(a,false),(b,true)}        -- 01??

noncomputable def best : Decoder := fun u => bit (choice (readKey u))
noncomputable def patched : Decoder := fun u => if u = fixKey then bit S else best u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem one_hole : ∀ v D, obs bit v D ≠ hole → ∃ m : Key Axis,
    send m ⊆ obs bit v D ∧ fits (obs bit v D) (bit (choice m)) := by
  intro v
  cases v <;> decide +kernel

theorem hits_rest (s : Sample Axis) (hs : s ∈ rows) (ne : s ≠ hole) : hit 1 best s := by
  obtain ⟨v,D,rfl⟩ := as_obs s ((mem_rows s).mp hs)
  obtain ⟨m,h,f⟩ := one_hole v D ne
  refine ⟨send m,h,by cases m <;> simp [send],?_⟩
  simpa only [best,read_send] using f

theorem sharp : (successes best).card = 68 := by
  classical
  have sub : rows.erase hole ⊆ successes best := by
    intro s h
    obtain ⟨n,r⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨r,hits_rest s r n⟩
  have l := card_le_card sub
  rw [card_erase_of_mem (by decide : hole ∈ rows), total] at l
  exact le_antisymm (upper best) l

/-- Only one extra message, not an unrestricted menu of all pairs, is needed. -/
theorem patch_ok : ∀ s ∈ rows, ∃ u, u ⊆ s ∧ (u.card ≤ 1 ∨ u = fixKey) ∧ fits s (patched u) := by
  intro s hs
  by_cases e : s = hole
  · subst s
    refine ⟨fixKey, by decide, Or.inr rfl, ?_⟩
    simp only [patched, ↓reduceIte]
    decide
  · obtain ⟨u,h,n,g⟩ := hits_rest s hs e
    have ne : u ≠ fixKey := by
      intro eq
      rw [eq] at n
      exact (by decide : ¬ fixKey.card ≤ 1) n
    refine ⟨u,h,Or.inl n,?_⟩
    simpa only [patched,ne,↓reduceIte] using g

theorem min_width : Comp H 2 ∧ ∀ k, Comp H k → 2 ≤ k := by
  constructor
  · apply comp_of_hits (dec:=patched)
    intro s hs
    obtain ⟨u,h,n,g⟩ := patch_ok s hs
    refine ⟨u,h,?_,g⟩
    rcases n with n|rfl
    · omega
    · decide
  · rintro k ⟨enc,dec,h⟩
    by_contra! hk
    apply no_comp
    refine ⟨enc,dec,?_⟩
    intro s hs
    obtain ⟨sub,n,g⟩ := h s hs
    exact ⟨sub,by omega,g⟩

#print axioms upper
#print axioms sharp
#print axioms min_width
end DeskSeparation
